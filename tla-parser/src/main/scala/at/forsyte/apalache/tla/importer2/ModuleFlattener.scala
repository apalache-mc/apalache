package at.forsyte.apalache.tla.importer2

import at.forsyte.apalache.io.annotations.store.AnnotationStore
import at.forsyte.apalache.tla.lir.UntypedPredefs._
import at.forsyte.apalache.tla.lir._
import at.forsyte.apalache.tla.lir.src.SourceStore
import at.forsyte.apalache.tla.lir.transformations.TransformationListener
import at.forsyte.apalache.tla.lir.transformations.impl.TrackerWithListeners

/**
 * Translate a specification that consists of several modules into a single module. The flat module has the declarations
 * of all extended modules, and the operators of all instances, e.g., `I!Op`. It does not have INSTANCE, LOCAL, inner
 * modules, and theorems. In addition, this class replaces `@` with the expression that it stands for.
 *
 * @param sourceStore
 *   the source locations of the original and flat modules
 * @param originalAnnotations
 *   the annotations of the original modules
 * @param flatAnnotations
 *   the storage for the annotations of the flat module. It is separate, as the type checker reads all annotations that
 *   it finds there.
 *
 * @author
 *   Igor Konnov
 */
class ModuleFlattener(
    sourceStore: SourceStore,
    originalAnnotations: AnnotationStore,
    flatAnnotations: AnnotationStore) {

  /**
   * @param rootName
   *   the name of the root module
   * @param modules
   *   the unflattened modules by their names
   * @return
   *   the flat version of the root module
   */
  def flatten(rootName: String, modules: Map[String, TlaModule]): TlaModule = {
    val root = SymbolTable.ofModules(modules)(rootName)
    val annotationCopier = new AnnotationCopier(findRedefinitions(root))
    val tracker = TrackerWithListeners(sourceStore, annotationCopier)
    val symbols = root.symbols.values
    val constants = symbols.map(_.decl).collect { case d: TlaConstDecl => d }.toSeq
    val variables = symbols.map(_.decl).collect { case d: TlaVarDecl => d }.toSeq
    // the constants and variables stay as they are
    (constants ++ variables).foreach(d => annotationCopier.onDeclTransformation(d, d))
    val scope = Scope((constants ++ variables).map(_.name).toSet)
    val (flattener, operators) = new ExprFlattener(Context(root), scope, tracker).defineOperators(symbols)
    val assumptions = for {
      module <- root.extended
      assumption <- module.module.assumeDeclarations
    } yield tracker.trackDecl { _ =>
      TlaAssumeDecl(assumption.definedName, flattener.in(Context(module)).flatten(assumption.body))
    }(assumption)
    TlaModule(rootName, constants ++ variables ++ operators ++ assumptions)
  }

  // When a module defines vars and has INSTANCE M, where M defines vars too, the module uses its own definition, and M uses
  // the other one. The first one is often there only to annotate vars of M with a type.
  private def findRedefinitions(root: SymbolTable): Map[UID, TlaDecl] = {
    val pairs = for {
      module <- root.extended
      instance <- module.module.declarations.collect { case i: TlaInstanceDecl if i.definedName.isEmpty => i }
      original <- module.findModule(instance.moduleName).exported
      own <- root.symbols.get(original.name) if own.decl.ID != original.decl.ID
    } yield original.decl.ID -> own.decl
    pairs.toMap
  }

  // If an operator has no annotations, use the annotations of its redefinition
  private class AnnotationCopier(redefinitions: Map[UID, TlaDecl]) extends TransformationListener {
    override def onTransformation(original: TlaEx, flat: TlaEx): Unit = ()

    override def onDeclTransformation(original: TlaDecl, flat: TlaDecl): Unit = {
      val candidates = original +: redefinitions.get(original.ID).toSeq
      val annotations = candidates.flatMap(d => originalAnnotations.get(d.ID)).find(_.nonEmpty)
      flatAnnotations += flat.ID -> annotations.getOrElse(Nil)
    }
  }
}
