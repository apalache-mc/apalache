package at.forsyte.apalache.tla.importer2

import at.forsyte.apalache.tla.imp.src.{SourceLocation => SanySourceLocation}
import at.forsyte.apalache.tla.imp.{AnnotationExtractor, SanyImporterException}
import at.forsyte.apalache.tla.lir.UntypedPredefs._
import at.forsyte.apalache.tla.lir._
import at.forsyte.apalache.tla.lir.oper._
import at.forsyte.apalache.tla.lir.src.{SourceLocation, SourceStore}
import at.forsyte.apalache.tla.lir.values.{TlaDecimal, TlaInt, TlaStr}
import tla2sany.semantic._

import scala.collection.mutable

/**
 * Translate TLA+ expressions, operator definitions, and instances. The translation preserves all names as written in
 * the specification, except for the operators in [[Builtins]] and the names of subexpressions, see [[Relocation]].
 *
 * @param modules
 *   the module that we translate, and the modules around it, if it is an inner module
 * @param sourceStore
 *   the storage for source locations
 * @param annotationExtractor
 *   the extractor of type annotations
 * @param moduleToFile
 *   the file names (without extensions) that differ from the corresponding module names
 * @param relocation
 *   how to refer to the symbols of a subexpression that is written elsewhere, if we translate one
 *
 * @author
 *   Igor Konnov
 */
class ExprTranslator(
    modules: Seq[ModuleNode],
    sourceStore: SourceStore,
    annotationExtractor: AnnotationExtractor,
    moduleToFile: Map[String, String],
    relocation: Option[Relocation] = None) {
  private val syntaxTranslator = new SyntaxTranslator(this)
  // the instances that a relocated subexpression needs, by their names
  private val instances = mutable.LinkedHashMap.empty[String, TlaInstanceDecl]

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

      case arg: OpArgNode =>
        translateOperatorArgument(arg.getOp)

      case letIn: LetInNode =>
        translateLetIn(letIn)

      case _: AtNode =>
        NameEx("@")

      case label: LabelNode =>
        val params = SanyInternals.parameters(label).map(p => ValEx(TlaStr(nameOf(p))))
        val body = translate(label.getBody.asInstanceOf[ExprNode])
        OperEx(TlaOper.label, body +: ValEx(TlaStr(label.getName.toString)) +: params: _*)

      case n =>
        throw new SanyImporterException("Unexpected subclass of tla2sany.ExprOrOpArgNode: " + n.getClass)
    }

    sourceStore.addRec(ex, locationOf(node))
  }

  /**
   * SANY replaces the name of a subexpression, e.g., `A!2` or `I!A!2`, with the expression itself. Translate this
   * expression, which may come from another module.
   */
  def translateSubexpression(node: ExprOrOpArgNode): TlaEx = translateSubexpression(node, Seq())._2

  /** The name of a symbol. It is the same as in the specification, unless we relocate a subexpression. */
  def nameOf(symbol: SymbolNode): String = relocation match {
    case None => symbol.getName.toString

    case Some(r) =>
      r.findHiddenModule(symbol).foreach(other => addInstance(r.instanceNameOf(other), other))
      r.nameOf(symbol)
  }

  def translateDefinition(node: OpDefNode): TlaOperDecl = translateDefinition(node, nameOf(node))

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
    val definition = Option(node.getName).map(context.getSymbol(_)).collect { case d: OpDefNode => d }
    val decl = TlaInstanceDecl(
        definition.map(nameOf),
        definition.map(_.getParams.toList.map(translateParam)).getOrElse(List()),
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

  private def translateParam(node: FormalParamNode): OperParam = OperParam(nameOf(node), node.getArity)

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
    lazy val args = node.getArgs.toSeq.map(translate)
    node.getOperator match {
      // Built-in values and operators do not belong to a module in the IR. Hence, I!Nat is just Nat, and I(x)!Len(q) is
      // Len(q). The arguments of the instance, such as x, are irrelevant, as the standard modules have no constants.
      case Builtins.Value(value) =>
        ValEx(value)

      case definition @ Builtins.Operator(_) =>
        applyOperator(definition, args.drop(definition.getArity - definition.getSource.getArity))

      case syntax: OpDefNode if syntax.getKind == ASTConstants.BuiltInKind =>
        syntaxTranslator.translate(node)

      case op if isLambda(op) || findReplacement(op).nonEmpty =>
        applyOperator(op, args)

      case op =>
        val (callee, ownArgs) = splitArguments(node, args)
        // constants, variables, and parameters are just names, whereas operators are applied even without arguments
        if (ownArgs.isEmpty && !op.isInstanceOf[OpDefNode]) callee else OperEx(TlaOper.apply, callee +: ownArgs: _*)
    }
  }

  // Apply an operator, except for the operators that have special syntax and the operators of instances with parameters
  private def applyOperator(operator: SymbolNode, args: Seq[TlaEx]): TlaEx = operator match {
    case Builtins.Operator(op) =>
      if (relocation.exists(_.replacements.nonEmpty)) {
        Substitution.checkOperator(op)
      }
      OperEx(op, args: _*)

    case lambda: OpDefNode if isLambda(lambda) =>
      // This is either the name of a subexpression, e.g., A(x)!2, or INSTANCE M WITH Op <- LAMBDA x: e. In contrast to
      // LAMBDA, we can apply an operator that is defined in LET-IN.
      val subexpression = translateLambda(lambda, "Subexpression")
      LetInEx(OperEx(TlaOper.apply, NameEx(subexpression.name) +: args: _*), subexpression)

    case _ =>
      findReplacement(operator) match {
        case Some(Replacement(arg: OpArgNode, translator)) =>
          translator.withInstances(_.applyOperator(arg.getOp, args))
        case Some(Replacement(ex, translator)) => translator.withInstances(_.translate(ex))
        case None                              => OperEx(TlaOper.apply, NameEx(nameOf(operator)) +: args: _*)
      }
  }

  // Translate an operator that is passed as an argument, e.g., B in A(B)
  private def translateOperatorArgument(operator: SymbolNode): TlaEx = operator match {
    case lambda: OpDefNode if isLambda(lambda) =>
      LetInEx(NameEx("LAMBDA"), translateLambda(lambda, "LAMBDA"))

    case _ =>
      findReplacement(operator)
        .map { case Replacement(node, translator) => translator.withInstances(_.translate(node)) }
        .getOrElse(NameEx(nameOf(operator)))
  }

  // Separate the instance arguments from the operator arguments; for example, split I(x)!Op(y) into I(x)!Op and y
  private def splitArguments(node: OpApplNode, args: Seq[TlaEx]): (TlaEx, Seq[TlaEx]) = {
    val name = nameOf(node.getOperator)
    val instances = SanyInternals.instances(node)
    if (instances.forall { case (_, nargs) => nargs == 0 }) {
      (NameEx(name), args)
    } else {
      val (instanceNames, nargs) = instances.unzip
      val operatorName = node.getOperator.getName.toString.stripPrefix(instanceNames.map(_ + "!").mkString)
      val members = instanceNames.tail :+ operatorName
      // relocation may change the name of the first instance
      val firstInstance: TlaEx = NameEx(name.stripSuffix(members.map("!" + _).mkString))
      nargs.zip(members).foldLeft((firstInstance, args)) { case ((instance, rest), (n, member)) =>
        (OperEx(TlaModuleOper.select, instance +: rest.take(n) :+ NameEx(member): _*), rest.drop(n))
      }
    }
  }

  // ------- Subexpressions that are written elsewhere -------

  private def isLambda(symbol: SymbolNode): Boolean = symbol.getName.toString == "LAMBDA"

  private def translateLambda(lambda: OpDefNode, name: String): TlaOperDecl =
    if (SanyInternals.isWrittenAsLambda(lambda)) {
      translateDefinition(lambda, name)
    } else {
      val (params, body) = translateSubexpression(lambda.getBody, lambda.getParams.toSeq)
      saveLocation(TlaOperDecl(name, params.toList, body), lambda)
    }

  // Translate a subexpression and the parameters that it depends on. For example, for I(p)!A(x)!2, these are p and x.
  private def translateSubexpression(
      node: ExprOrOpArgNode,
      params: Seq[FormalParamNode]): (Seq[OperParam], TlaEx) = node match {
    case instance: SubstInNode =>
      // the expression comes from an instance. In I(p) == INSTANCE M WITH u <- p, only the replacements refer to p.
      val (instanceParams, otherParams) = params.partition(p => instance.getLocation.includes(p.getLocation))
      val (innerParams, ex) = enter(instance, instanceParams).translateSubexpression(instance.getBody, otherParams)
      (instanceParams.map(translateParam) ++ innerParams, ex)

    case _ =>
      val translator = relocate(relocation.getOrElse(new Relocation(modules)))
      (params.map(translator.translateParam), translator.withInstances(_.translate(node)))
  }

  private def relocate(newRelocation: Relocation): ExprTranslator =
    new ExprTranslator(modules, sourceStore, annotationExtractor, moduleToFile, Some(newRelocation))

  // The translator for the expressions of an instantiated module. The parameters of the instance are visible to its
  // replacements, but not to these expressions.
  private def enter(instance: SubstInNode, params: Seq[FormalParamNode]): ExprTranslator = {
    val replacements = instance.getSubsts.toSeq.map(s => (s.getOp: SymbolNode) -> Replacement(s.getExpr, this))
    val names = params.map(nameOf).toSet ++
      instance.getSubsts.flatMap(s => UsedNames(withInstances(_.translate(s.getExpr))))
    // for I!Op, both I and I!Op are free names
    val freeNames = names ++ names.map(_.takeWhile(_ != '!')).filter(_.nonEmpty)
    relocate(relocation.getOrElse(new Relocation(modules)).enter(replacements.toMap, freeNames))
  }

  private def findReplacement(symbol: SymbolNode): Option[Replacement] =
    relocation.flatMap(_.replacements.get(symbol))

  // Translate an expression, and wrap it with the instances that it needs
  private def withInstances(translate: ExprTranslator => TlaEx): TlaEx = {
    val translator =
      new ExprTranslator(modules, sourceStore, annotationExtractor, moduleToFile, relocation)
    val ex = translate(translator)
    if (translator.instances.isEmpty) ex else LetInEx(ex, translator.instances.values.map(LetInstance(_)).toSeq: _*)
  }

  // Make the operators of another module available to a relocated subexpression
  private def addInstance(name: String, other: ModuleNode): Unit =
    if (!instances.contains(name)) {
      val substitutions =
        Relocation.parameters(other).map(p => p.getName.toString -> translateOperatorArgument(p))
      instances += name -> TlaInstanceDecl(Some(name), List(), other.getName.toString, substitutions)
    }
}
