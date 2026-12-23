package at.forsyte.apalache.tla.lir

/**
 * A declaration, e.g., of a variable, constant, or an operator. Technically, this class should be called TlaDef, as we
 * are dealing with TLA+ definitions, see Specifying Systems, Ch. 17.3. Unfortunately, there are variable declarations
 * and operator definitions...
 */
abstract class TlaDecl(implicit val typeTag: TypeTag) extends Identifiable with Serializable with TypeTagged[TlaDecl] {
  def name: String
}

/**
 * A module as a basic unit that contains declarations.
 *
 * @param name
 *   the module name
 * @param declarations
 *   all kinds of declarations
 * @param extendsModules
 *   the names of the modules in EXTENDS. Only the unflattened output of the parser fills it in, see
 *   [[TlaInstanceDecl]]. Otherwise, the declarations of the extended modules are part of `declarations`.
 */
case class TlaModule(name: String, declarations: Seq[TlaDecl], extendsModules: Seq[String] = Seq())
    extends Serializable {
  def constDeclarations: Seq[TlaConstDecl] = {
    declarations.collect { case d: TlaConstDecl => d }
  }

  def varDeclarations: Seq[TlaVarDecl] = {
    declarations.collect { case d: TlaVarDecl => d }
  }

  def operDeclarations: Seq[TlaOperDecl] = {
    declarations.collect { case d: TlaOperDecl => d }
  }

  def assumeDeclarations: Seq[TlaAssumeDecl] = {
    declarations.collect { case d: TlaAssumeDecl => d }
  }

  override def toString: String = {
    "TlaModule(%s) {\n%s\n}".format(name, declarations.mkString("\n"))
  }
}

/**
 * A trait to include a set of properties to a transformed TLA Module
 */
trait TlaModuleProperties {
  _: TlaModule =>
  var properties: Set[ModuleProperty.Value] = Set()
}

/** a constant as defined by CONSTANT */
case class TlaConstDecl(name: String)(implicit typeTag: TypeTag) extends TlaDecl with Serializable {
  override def withTag(newTypeTag: TypeTag): TlaConstDecl = TlaConstDecl(name)(newTypeTag)
}

/** a variable as defined by VARIABLE */
case class TlaVarDecl(name: String)(implicit typeTag: TypeTag) extends TlaDecl with Serializable {
  override def withTag(newTypeTag: TypeTag): TlaVarDecl = TlaVarDecl(name)(newTypeTag)
}

/**
 * An assumption defined by ASSUME(...)
 *
 * @param definedName
 *   optional assumption name, like name in `ASSUME name == x = 4`, or none, like in `ASSUME x = 4`
 * @param body
 *   the assumption body
 */
case class TlaAssumeDecl(definedName: Option[String], body: TlaEx)(implicit typeTag: TypeTag)
    extends TlaDecl with Serializable {
  override val name: String = definedName.getOrElse("ASSUME" + body.ID)

  override def withTag(newTypeTag: TypeTag): TlaAssumeDecl = TlaAssumeDecl(definedName, body)(newTypeTag)
}

/**
 * <p>An operator definition, e.g. A == 1 + 2, or B(x, y) == x + y, or (C(f(_, _), x, y) == f(x, y).</p>
 *
 * <p>If the operator is recursive, then the operator body contains OperEx(TlaOper.apply, NameEx(operName), ...).</p>
 *
 * <p>Note that the body and formal parameters are declared as variables, which can be overwritten later. We need them
 * to deal with INSTANCE and alpha-conversion during import. Similarly, isRecursive is false by default, but it can be
 * set to true during instantiation. </p>
 *
 * @param name
 *   operator name
 * @param formalParams
 *   formal parameters
 * @param body
 *   operator definition, that is a TLA+ expression that captures the operator definition
 */
case class TlaOperDecl(name: String, var formalParams: List[OperParam], var body: TlaEx)(implicit typeTag: TypeTag)
    extends TlaDecl with Serializable {

  /**
   * Is the operator definition recursive? Similar to body, this is a variable that can be changed later.
   */
  var isRecursive: Boolean = false

  // Temporary solution, until #345 is resolved
  def copy(
      name: String = this.name,
      formalParams: List[OperParam] = this.formalParams,
      body: TlaEx = this.body,
    )(implicit copyTypeTag: TypeTag = typeTag): TlaOperDecl = {
    val ret = TlaOperDecl(name, formalParams, body)(copyTypeTag)
    ret.isRecursive = this.isRecursive
    ret
  }

  override def withTag(newTypeTag: TypeTag): TlaOperDecl = copy()(newTypeTag)
}

/**
 * <p>An instance declaration `I(p1, ..., pk) == INSTANCE M WITH x1 <- e1, ..., xn <- en`, or `INSTANCE M WITH ...`
 * without a name. Only the unflattened output of the parser (`parse --no-flatten`) contains instance declarations.
 * Everywhere else, SANY's flattening has replaced them with the instantiated operators, such as `I!Op`.</p>
 *
 * @param definedName
 *   the instance name, like `I` in `I == INSTANCE M`, or none, like in `INSTANCE M`
 * @param formalParams
 *   the parameters of the instance, like `p1, ..., pk` in `I(p1, ..., pk) == INSTANCE M`
 * @param moduleName
 *   the name of the instantiated module
 * @param substitutions
 *   the substitutions `x <- e` as SANY reports them, including the implicit ones like `x <- x`
 * @param isLocal
 *   whether the instance is LOCAL
 */
case class TlaInstanceDecl(
    definedName: Option[String],
    formalParams: List[OperParam],
    moduleName: String,
    substitutions: Seq[(String, TlaEx)],
    isLocal: Boolean,
  )(implicit typeTag: TypeTag)
    extends TlaDecl {
  override val name: String = definedName.getOrElse("INSTANCE" + ID)

  override def withTag(newTypeTag: TypeTag): TlaInstanceDecl =
    TlaInstanceDecl(definedName, formalParams, moduleName, substitutions, isLocal)(newTypeTag)
}

/**
 * <p>A THEOREM declaration. Currently, we do not support operators that are typically used in the proofs.</p>
 *
 * @param name
 *   theorem name
 * @param body
 *   theorem statement
 */
case class TlaTheoremDecl(name: String, body: TlaEx)(implicit typeTag: TypeTag) extends TlaDecl {
  override def withTag(newTypeTag: TypeTag): TlaTheoremDecl = TlaTheoremDecl(name, body)(newTypeTag)
}
