package at.forsyte.apalache.tla.importer2

import tla2sany.semantic._

/**
 * The name of a subexpression, e.g., `I!A!2`, stands for an expression that is written elsewhere, often in another
 * module. SANY replaces the name with this expression. In its new place, the names in the expression may have another
 * meaning, or no meaning at all. This class tells us how to refer to the symbols of the expression there.
 *
 * For example, let `I == INSTANCE M WITH u <- x`, where `M` defines `A == <<1, \E y \in S: y > u>>`. In this case,
 * `I!A!2` becomes `LET Instance_M == INSTANCE M WITH u <- x IN \E y \in Instance_M!S: y > x`.
 *
 * @param targets
 *   the module that refers to the subexpression, and the modules around it, if it is an inner module
 * @param replacements
 *   the expressions that INSTANCE substitutes for constants and variables, e.g., `x` for `u`
 * @param freeNames
 *   the names in the replacements. To avoid capture, the names that are bound in the subexpression must be different.
 *
 * @author
 *   Igor Konnov
 */
class Relocation(
    targets: Seq[ModuleNode],
    val replacements: Map[SymbolNode, Replacement] = Map.empty,
    freeNames: Set[String] = Set.empty) {
  // none of the free names ends with this suffix
  private val suffix = LazyList.from(1).map(i => s"_$i").find(s => !freeNames.exists(_.endsWith(s))).get

  /** Relocate an expression from a module that is instantiated in the current module. */
  def enter(newReplacements: Map[SymbolNode, Replacement], newFreeNames: Set[String]): Relocation =
    // keep the old replacements, as an inner module can refer to the constants and variables of the module around it
    new Relocation(targets, replacements ++ newReplacements, freeNames ++ newFreeNames)

  /** The name of a symbol in the target module, provided that the symbol has no replacement. */
  def nameOf(symbol: SymbolNode): String = {
    val name = symbol.getName.toString
    symbol match {
      case _: OpDeclNode                                                     => name
      case builtin: OpDefNode if builtin.getKind == ASTConstants.BuiltInKind => name
      case _ if findModule(symbol).isEmpty                                   => rename(name)
      case _ => findHiddenModule(symbol).map(instanceNameOf(_) + "!" + name).getOrElse(name)
    }
  }

  /** The module that we have to instantiate to refer to the symbol, if it is not visible in the target module. */
  def findHiddenModule(symbol: SymbolNode): Option[ModuleNode] = findModule(symbol).filterNot(isVisible(symbol, _))

  /** The name for the instance of a hidden module. */
  def instanceNameOf(module: ModuleNode): String = rename(s"Instance_${module.getName}")

  /**
   * Rename a bound variable, a parameter, or an operator in LET-IN if its name is among the free names. For the
   * operator `J!Op` of an instance in LET-IN, rename the instance.
   */
  def rename(name: String): String = {
    val (first, rest) = name.span(_ != '!')
    // different names have to stay different, so we also rename the names that already have the suffix
    if (freeNames.contains(first) || first.endsWith(suffix)) first + suffix + rest else name
  }

  // Find the module of a definition, unless it is inside LET-IN
  private def findModule(symbol: SymbolNode): Option[ModuleNode] = symbol match {
    case operator: OpDefNode if operator.getKind != ASTConstants.BuiltInKind =>
      // SANY copies the operators of an instance. The copies have the same source.
      Some(operator.getOriginallyDefinedInModuleNode).filter(_.getOpDefs.exists { d =>
        d.getName == operator.getName && d.getSource == operator.getSource
      })
    case fact: ThmOrAssumpDefNode => Some(fact.getOriginallyDefinedInModuleNode)
    case _                        => None
  }

  // Whether the definition has the same name and the same meaning in the target module
  private def isVisible(definition: SymbolNode, module: ModuleNode): Boolean =
    targets.exists(_.getContext.getSymbol(definition.getName) == definition) &&
      !Relocation.parameters(module).exists(replacements.contains)
}

/** An expression that replaces a constant or a variable, and the translator of the module that contains it. */
case class Replacement(node: ExprOrOpArgNode, translator: ExprTranslator)

object Relocation {

  /** The constants and variables that INSTANCE replaces. */
  def parameters(module: ModuleNode): Seq[OpDeclNode] = module.getConstantDecls.toSeq ++ module.getVariableDecls
}
