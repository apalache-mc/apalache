package at.forsyte.apalache.tla.importer2

import at.forsyte.apalache.tla.imp.src.{SourceLocation => SanySourceLocation}
import at.forsyte.apalache.tla.imp.{AnnotationExtractor, SanyImporterException}
import at.forsyte.apalache.tla.lir.UntypedPredefs._
import at.forsyte.apalache.tla.lir._
import at.forsyte.apalache.tla.lir.oper._
import at.forsyte.apalache.tla.lir.src.{SourceLocation, SourceStore}
import at.forsyte.apalache.tla.lir.values.{TlaDecimal, TlaInt, TlaStr}
import tla2sany.semantic._

/**
 * Translate TLA+ expressions, operator definitions, and instances. The translation preserves all names as written in
 * the specification, except for the operators in [[Builtins]]. It does not inspect other modules.
 *
 * @param sourceStore
 *   the storage for source locations
 * @param annotationExtractor
 *   the extractor of type annotations
 * @param moduleToFile
 *   the file names (without extensions) that differ from the corresponding module names
 *
 * @author
 *   Igor Konnov
 */
class ExprTranslator(
    sourceStore: SourceStore,
    annotationExtractor: AnnotationExtractor,
    moduleToFile: Map[String, String]) {
  private val syntaxTranslator = new SyntaxTranslator(this)

  def translate(node: ExprOrOpArgNode): TlaEx = {
    val ex = node match {
      case num: NumeralNode =>
        ValEx(TlaInt(Option(num.bigVal()).map(BigInt(_)).getOrElse(BigInt(num.`val`()))))

      case str: StringNode =>
        // internalize the string, so several occurrences of the same string are kept as the same object
        ValEx(TlaStr(str.getRep.toString.intern()))

      case dec: DecimalNode =>
        // the normal math exponent is the negated scale
        ValEx(
            TlaDecimal(Option(dec.bigVal()).map(BigDecimal(_)).getOrElse(BigDecimal(dec.mantissa(), -dec.exponent()))))

      case app: OpApplNode =>
        translateApplication(app)

      case arg: OpArgNode if arg.getOp.getName.toString == "LAMBDA" =>
        LetInEx(NameEx("LAMBDA"), translateDefinition(arg.getOp.asInstanceOf[OpDefNode]))

      case arg: OpArgNode =>
        // an operator that is passed as an argument, e.g., B in A(B)
        NameEx(arg.getName.toString)

      case letIn: LetInNode =>
        translateLetIn(letIn)

      case instance: SubstInNode =>
        // SANY has replaced the name of a subexpression, e.g., I!A!2, with the expression from the instantiated module
        val module = instance.getInstantiatedModule.getName.toString
        val declaration = TlaInstanceDecl(None, List(), module, translateSubstitutions(instance.getSubsts.toSeq))
        LetInEx(translate(instance.getBody), LetInstance(declaration))

      case _: AtNode =>
        NameEx("@")

      case label: LabelNode =>
        val params = SanyInternals.parameters(label).map(p => ValEx(TlaStr(p.getName.toString)))
        val body = translate(label.getBody.asInstanceOf[ExprNode])
        OperEx(TlaOper.label, body +: ValEx(TlaStr(label.getName.toString)) +: params: _*)

      case n =>
        throw new SanyImporterException("Unexpected subclass of tla2sany.ExprOrOpArgNode: " + n.getClass)
    }

    sourceStore.addRec(ex, locationOf(node))
  }

  def translateDefinition(node: OpDefNode): TlaOperDecl = translateDefinition(node, node.getName.toString)

  private def translateDefinition(node: OpDefNode, name: String): TlaOperDecl = {
    val decl = TlaOperDecl(name, node.getParams.toList.map(translateParam), translate(node.getBody))
    decl.isRecursive = node.getInRecursive
    decl.isLocal = node.isLocal
    saveLocationAndAnnotations(decl, node)
  }

  /**
   * Translate `I(p) == INSTANCE M WITH x <- e` or `INSTANCE M WITH x <- e`.
   *
   * @param node
   *   an instance
   * @param context
   *   the context in which SANY declared the instance
   */
  def translateInstance(node: InstanceNode, context: Context): TlaInstanceDecl = {
    val name = Option(node.getName)
    val params = name.map(context.getSymbol(_)).collect { case d: OpDefNode => d.getParams.toList }.getOrElse(List())
    val decl = TlaInstanceDecl(
        name.map(_.toString),
        params.map(translateParam),
        node.getModule.getName.toString,
        translateSubstitutions(SanyInternals.substitutions(node)),
        node.getLocal,
    )
    saveLocation(decl, node)
  }

  def saveLocation[T <: TlaDecl](decl: T, node: SemanticNode): T = {
    sourceStore.add(decl.ID, locationOf(node))
    decl
  }

  private def locationOf(node: SemanticNode): SourceLocation = {
    val location = SanySourceLocation(node.getLocation)
    SourceLocation(moduleToFile.getOrElse(location.filename, location.filename), location.region)
  }

  def saveLocationAndAnnotations[T <: TlaDecl](decl: T, node: OpDefOrDeclNode): T = {
    annotationExtractor.parseAndSave(decl.ID, node)
    saveLocation(decl, node)
  }

  private def translateParam(node: FormalParamNode): OperParam = OperParam(node.getName.toString, node.getArity)

  private def translateSubstitutions(substitutions: Seq[Subst]): Seq[(String, TlaEx)] =
    substitutions.map(s => s.getOp.getName.toString -> translate(s.getExpr))

  private def translateLetIn(node: LetInNode): TlaEx = {
    // For every operator of an instance, SANY has a copy of its definition, e.g., I!Op. We only keep the instance itself.
    val definitions = node.getLets.toSeq.filter(d => d.getSource == d)
    val instances = node.getChildren.toSeq.collect { case instance: InstanceNode => instance }
    val decls = (definitions ++ instances).sortBy(_.getLocation).collect {
      case definition: OpDefNode  => translateDefinition(definition)
      case instance: InstanceNode => saveLocation(LetInstance(translateInstance(instance, node.context)), instance)
    }
    LetInEx(translate(node.getBody), decls: _*)
  }

  private def translateApplication(node: OpApplNode): TlaEx = {
    val name = node.getOperator.getName.toString
    node.getOperator match {
      // Built-in values and operators do not belong to a module in the IR. Hence, I!Nat is just Nat, and I(x)!Len(q) is
      // Len(q). The arguments of the instance, such as x, are irrelevant, as the standard modules have no constants.
      case Builtins.Value(value) =>
        ValEx(value)

      case definition @ Builtins.Operator(op) =>
        val numInstanceArgs = definition.getArity - definition.getSource.getArity
        OperEx(op, node.getArgs.toSeq.drop(numInstanceArgs).map(translate): _*)

      case syntax: OpDefNode if syntax.getKind == ASTConstants.BuiltInKind =>
        syntaxTranslator.translate(node)

      case lambda: OpDefNode if name == "LAMBDA" =>
        // SANY has replaced the name of a subexpression, e.g., A(x)!2, with an operator. Unlike LAMBDA, we can apply it.
        val subexpression = translateDefinition(lambda, "Subexpression")
        val args = node.getArgs.toSeq.map(translate)
        LetInEx(OperEx(TlaOper.apply, NameEx(subexpression.name) +: args: _*), subexpression)

      case op =>
        val (callee, args) = splitArguments(node, name)
        // constants, variables, and parameters are just names, whereas operators are applied even without arguments
        if (args.isEmpty && !op.isInstanceOf[OpDefNode]) callee else OperEx(TlaOper.apply, callee +: args: _*)
    }
  }

  // Separate the instance arguments from the operator arguments; for example, split I(x)!Op(y) into I(x)!Op and y
  private def splitArguments(node: OpApplNode, name: String): (TlaEx, Seq[TlaEx]) = {
    val args = node.getArgs.toSeq.map(translate)
    val instances = SanyInternals.instances(node)
    if (instances.forall { case (_, nargs) => nargs == 0 }) {
      (NameEx(name), args)
    } else {
      val (instanceNames, nargs) = instances.unzip
      val members = instanceNames.tail :+ name.stripPrefix(instanceNames.map(_ + "!").mkString)
      nargs.zip(members).foldLeft((NameEx(instanceNames.head): TlaEx, args)) { case ((instance, rest), (n, member)) =>
        (OperEx(TlaModuleOper.select, instance +: rest.take(n) :+ NameEx(member): _*), rest.drop(n))
      }
    }
  }
}
