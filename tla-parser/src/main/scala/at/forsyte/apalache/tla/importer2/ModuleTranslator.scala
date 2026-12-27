package at.forsyte.apalache.tla.importer2

import at.forsyte.apalache.io.annotations.store._
import at.forsyte.apalache.tla.imp.{AnnotationExtractor, SanyImporterException}
import at.forsyte.apalache.tla.lir.UntypedPredefs._
import at.forsyte.apalache.tla.lir._
import at.forsyte.apalache.tla.lir.oper.TlaTheoremOper
import at.forsyte.apalache.tla.lir.src.SourceStore
import at.forsyte.apalache.tla.lir.values.{TlaInt, TlaStr}
import tla2sany.semantic._

/**
 * Translate the declarations that are written in a module, in the order of their appearance. We do not translate proofs
 * and top-level USE and HIDE.
 *
 * @author
 *   Igor Konnov
 */
class ModuleTranslator(
    sourceStore: SourceStore,
    annotationStore: AnnotationStore,
    moduleToFile: Map[String, String] = Map.empty) {
  private val annotationExtractor = new AnnotationExtractor(annotationStore)

  def translate(module: ModuleNode): TlaModule = translate(module, Seq())

  private def translate(module: ModuleNode, enclosing: Seq[ModuleNode]): TlaModule = {
    val modules = module +: enclosing
    val exprTranslator = new ExprTranslator(modules, sourceStore, annotationExtractor, moduleToFile)
    // for every operator of an instance, SANY has a copy of its definition, e.g., I!Op, but its source is Op
    val definitions = module.getOpDefs.filter(d => d.getSource == d)
    val nodes = Seq.empty[SemanticNode] ++ module.getConstantDecls ++ module.getVariableDecls ++ definitions ++
      module.getInstances ++ module.getInnerModules ++ module.getAssumptions ++ module.getTheorems
    // SANY also gives us the declarations of other modules that come from EXTENDS and INSTANCE, including inner modules
    val ownNodes = nodes.filter { node =>
      module.getLocation.includes(node.getLocation) &&
      !module.getInnerModules.exists(inner => inner != node && inner.getLocation.includes(node.getLocation))
    }
    val declarations = ownNodes.sortBy(_.getLocation).map(translateDeclaration(modules, exprTranslator, _))
    TlaModule(module.getName.toString, declarations, SanyInternals.extendedModules(module))
  }

  private def translateDeclaration(
      modules: Seq[ModuleNode],
      exprTranslator: ExprTranslator,
      node: SemanticNode): TlaDecl = node match {
    case constant: OpDeclNode if constant.getKind == ASTConstants.ConstantDeclKind =>
      val decl = TlaConstDecl(constant.getName.toString)
      decl.arity = constant.getArity
      exprTranslator.saveLocationAndAnnotations(decl, constant)

    case variable: OpDeclNode =>
      exprTranslator.saveLocationAndAnnotations(TlaVarDecl(variable.getName.toString), variable)

    case definition: OpDefNode =>
      exprTranslator.translateDefinition(definition)

    case instance: InstanceNode =>
      exprTranslator.translateInstance(instance, modules.head.getContext)

    case inner: ModuleNode =>
      exprTranslator.saveLocation(TlaInnerModuleDecl(translate(inner, modules)), inner)

    case assumption: AssumeNode =>
      val name = Option(assumption.getDef).map(_.getName.toString)
      exprTranslator.saveLocation(TlaAssumeDecl(name, exprTranslator.translate(assumption.getAssume)), assumption)

    case theorem: TheoremNode =>
      val name = Option(theorem.getDef).map(_.getName.toString)
      exprTranslator.saveLocation(TlaTheoremDecl(name, translateFact(exprTranslator, theorem.getTheorem)), theorem)

    case _ =>
      throw new SanyImporterException(s"${node.getLocation}: Unexpected declaration")
  }

  // Translate an expression, ASSUME A, B PROVE C, or an assumption such as NEW x \in S
  private def translateFact(exprTranslator: ExprTranslator, node: SemanticNode): TlaEx = node match {
    case ex: ExprNode =>
      exprTranslator.translate(ex)

    case sequent: AssumeProveNode =>
      OperEx(TlaTheoremOper.assumeProve,
          (sequent.getAssumes.toSeq :+ sequent.getProve).map(translateFact(exprTranslator, _)): _*)

    case symbol: NewSymbNode =>
      val decl = symbol.getOpDeclNode
      val set = Option(symbol.getSet).map(exprTranslator.translate)
      val kind = ModuleTranslator.newSymbolKinds(decl.getKind)
      OperEx(TlaTheoremOper.declare,
          Seq(ValEx(TlaStr(kind)), NameEx(decl.getName.toString), ValEx(TlaInt(decl.getArity))) ++ set: _*)

    case _ =>
      throw new SanyImporterException(s"${node.getLocation}: Unexpected expression in a theorem")
  }
}

object ModuleTranslator {
  // how users write the kinds of new symbols, e.g., NEW ACTION A
  private val newSymbolKinds: Map[Int, String] = Map(
      ASTConstants.NewConstantKind -> "CONSTANT",
      ASTConstants.NewVariableKind -> "VARIABLE",
      ASTConstants.NewStateKind -> "STATE",
      ASTConstants.NewActionKind -> "ACTION",
      ASTConstants.NewTemporalKind -> "TEMPORAL",
  )
}
