package at.forsyte.apalache.tla.importer2

import at.forsyte.apalache.tla.imp.SanyImporterException
import at.forsyte.apalache.tla.lir._

import scala.collection.immutable.SeqMap

/**
 * A declaration that is visible in a module.
 *
 * @param decl
 *   the declaration
 * @param home
 *   the module that contains the declaration
 * @param via
 *   the instances without a name that make the declaration visible, starting with the outermost one. For example, if
 *   module `A` has `INSTANCE B`, and module `B` has `INSTANCE C`, then the operators of `C` are visible in `A` via
 *   these two instances.
 * @param isLocal
 *   whether the declaration is hidden from the modules that extend or instantiate the module
 */
case class Symbol(
    decl: TlaDecl,
    home: SymbolTable,
    via: List[Import] = Nil,
    isLocal: Boolean = false) {
  def name: String = decl.name
}

/** INSTANCE without a name, and the module that contains it. */
case class Import(instance: TlaInstanceDecl, home: SymbolTable)

/**
 * The declarations that are visible in a module. They come from the module itself, from EXTENDS, from INSTANCE without
 * a name, and from the enclosing module.
 *
 * @param module
 *   an unflattened module
 * @param enclosing
 *   the module around it, if it is an inner module
 * @param topLevel
 *   all modules that are not inner ones, by their names
 */
class SymbolTable(val module: TlaModule, enclosing: Option[SymbolTable], topLevel: => Map[String, SymbolTable]) {
  private lazy val directlyExtended: Seq[SymbolTable] = module.extendsModules.map(findOutside)

  /** The modules that this module extends, directly or indirectly, followed by the module itself. */
  lazy val extended: Seq[SymbolTable] = (directlyExtended.flatMap(_.extended) :+ this).distinct

  /**
   * All symbols except those of the enclosing module. If a name is defined multiple times, the first definition counts.
   */
  lazy val symbols: SeqMap[String, Symbol] = {
    val own = module.declarations.flatMap {
      case instance: TlaInstanceDecl if instance.definedName.isEmpty =>
        val via = Import(instance, this)
        findModule(instance.moduleName).exported
          .filterNot(isReplaceable)
          .map(s => s.copy(via = via +: s.via, isLocal = instance.isLocal))

      case instance: TlaInstanceDecl => Seq(Symbol(instance, this, isLocal = instance.isLocal))
      case operator: TlaOperDecl     => Seq(Symbol(operator, this, isLocal = operator.isLocal))
      case _: TlaInnerModuleDecl     => Seq()
      case decl                      => Seq(Symbol(decl, this))
    }
    (directlyExtended.flatMap(_.exported) ++ own).distinctBy(_.name).map(s => s.name -> s).to(SeqMap)
  }

  /** The symbols that are visible in the modules that extend or instantiate this module. */
  def exported: Seq[Symbol] = symbols.values.filterNot(_.isLocal).toSeq

  /** The names of the constants and variables in this module and its enclosing modules. INSTANCE can replace them. */
  lazy val replaceableNames: Set[String] =
    symbols.values.filter(isReplaceable).map(_.name).toSet ++ enclosing.map(_.replaceableNames).getOrElse(Set())

  def findSymbol(name: String): Option[Symbol] = symbols.get(name).orElse(enclosing.flatMap(_.findSymbol(name)))

  /** Find a module that is mentioned in INSTANCE. */
  def findModule(name: String): SymbolTable = innerModules.getOrElse(name, findOutside(name))

  private lazy val innerModules: Map[String, SymbolTable] =
    directlyExtended.flatMap(_.innerModules).toMap ++ module.declarations.collect { case TlaInnerModuleDecl(inner) =>
      inner.name -> new SymbolTable(inner, Some(this), topLevel)
    }

  private def findOutside(name: String): SymbolTable = enclosing.map(_.findModule(name)).getOrElse {
    topLevel.getOrElse(name, throw new SanyImporterException(s"Module ${module.name} needs an unknown module $name"))
  }

  private def isReplaceable(symbol: Symbol): Boolean = symbol.decl match {
    case _: TlaConstDecl | _: TlaVarDecl => true
    case _                               => false
  }
}

object SymbolTable {

  /** Create the tables for all modules of a specification. */
  def ofModules(modules: Map[String, TlaModule]): Map[String, SymbolTable] = {
    lazy val tables: Map[String, SymbolTable] = modules.map { case (name, module) =>
      name -> new SymbolTable(module, None, tables)
    }
    tables
  }
}
