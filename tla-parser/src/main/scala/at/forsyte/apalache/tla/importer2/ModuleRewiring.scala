package at.forsyte.apalache.tla.importer2

import at.forsyte.apalache.io.annotations.store.AnnotationStore
import at.forsyte.apalache.tla.imp.{SanyLoader, SanyNameToStream, StandardLibrary}
import at.forsyte.apalache.tla.lir.UntypedPredefs._
import at.forsyte.apalache.tla.lir._
import at.forsyte.apalache.tla.lir.src.SourceStore

import scala.annotation.tailrec
import scala.io.Source

/**
 * Apalache has its own definitions for several standard modules and community modules, e.g., with type annotations, or
 * with folds instead of recursion. This class replaces the original definitions with the definitions by Apalache, if
 * they have the same name and the same number of parameters.
 *
 * The other definitions of these modules do not have type annotations, and the type checker may reject them. Hence, we
 * keep only those that the specification uses.
 *
 * @author
 *   Igor Konnov
 */
class ModuleRewiring(sourceStore: SourceStore, annotationStore: AnnotationStore) {
  // e.g., Sequences -> __rewire_sequences_in_apalache
  private val moduleToFile = StandardLibrary.wiredModules.map { case (original, replacement) =>
    original.stripSuffix(".tla") -> replacement.stripSuffix(".tla")
  }
  private val loader = new SanyLoader(SanyNameToStream(_))
  private val translator = new ModuleTranslator(sourceStore, annotationStore, moduleToFile)

  /**
   * @param rootName
   *   the name of the root module. Its definitions are never replaced.
   * @param modules
   *   the unflattened modules of a specification by their names
   * @return
   *   the rewired modules by their names, including the modules that the new definitions need
   */
  def rewire(rootName: String, modules: Map[String, TlaModule]): Map[String, TlaModule] = {
    val wired = moduleToFile.keySet.intersect(modules.keySet) - rootName
    if (wired.isEmpty) {
      modules
    } else {
      val loaded = loadReplacements(wired, modules.keySet -- wired)
      val rewired = wired.map(name => name -> replaceDefinitions(modules(name), loaded(name)))
      val originalIds = wired.flatMap(modules(_).operDeclarations).map(_.ID)
      removeUnused(modules ++ loaded ++ rewired, originalIds)
    }
  }

  // Load the modules by Apalache and the modules that they import, except for the known ones
  private def loadReplacements(names: Set[String], known: Set[String]): Map[String, TlaModule] = {
    val instances = names.map(name => s"${name}_ == INSTANCE $name\n").mkString
    val source = Source.fromString(s"---- MODULE Rewiring ----\n$instances====\n")
    val (rootName, modules) = loader.loadFromSource(source, Seq()) { node =>
      if (known(node.getName.toString)) None else Some(translator.translate(node))
    }
    (modules - rootName).collect { case (name, Some(module)) => name -> module }
  }

  private def replaceDefinitions(original: TlaModule, replacement: TlaModule): TlaModule = {
    def signature(d: TlaOperDecl): (String, Int) = (d.name, d.formalParams.length)

    val replaceable = original.operDeclarations.filterNot(_.isLocal).map(signature).toSet
    val (newDefinitions, helpers) = replacement.operDeclarations.partition(d => replaceable(signature(d)))
    val signatureToDefinition = newDefinitions.map(d => signature(d) -> d).toMap
    val declarations = original.declarations.map {
      case d: TlaOperDecl if !d.isLocal => signatureToDefinition.getOrElse(signature(d), d)
      case d                            => d
    }
    // The new definitions may need other modules and operators. Hide them, as the original module does not have them.
    helpers.foreach { _.isLocal = true }
    val extended = replacement.extendsModules.map(TlaInstanceDecl(None, List(), _, Seq(), isLocal = true))
    val instances = replacement.declarations.collect { case d: TlaInstanceDecl => d.copy(isLocal = true) }
    if (newDefinitions.isEmpty) original
    else original.copy(declarations = declarations ++ helpers ++ extended ++ instances)
  }

  // Remove the original definitions that are not used in the other declarations, directly or indirectly
  private def removeUnused(modules: Map[String, TlaModule], originalIds: Set[UID]): Map[String, TlaModule] = {
    val (originals, others) = modules.values.flatMap(_.declarations).partition(d => originalIds(d.ID))

    @tailrec
    def addUsed(names: Set[String]): Set[String] = {
      val newNames = names ++ originals.filter(d => names(d.name)).flatMap(namesIn)
      if (newNames.size == names.size) names else addUsed(newNames)
    }

    val used = addUsed(others.flatMap(namesIn).toSet)
    modules.map { case (name, module) =>
      name -> module.copy(declarations = module.declarations.filter(d => !originalIds(d.ID) || used(d.name)))
    }
  }

  // The names in a declaration. For the name of an instantiated operator, e.g., I!Op, this gives us I and Op.
  private def namesIn(decl: TlaDecl): Set[String] = UsedNames(decl).flatMap(_.split('!'))
}
