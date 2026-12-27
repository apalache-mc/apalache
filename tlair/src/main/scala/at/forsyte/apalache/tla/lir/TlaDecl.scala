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
 *   the names of the modules in EXTENDS. This list is empty after flattening, as the declarations of the extended
 *   modules become part of `declarations`.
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

  /**
   * The number of parameters, if the constant is an operator, e.g., 2 for CONSTANT Op(_, _). Otherwise, 0.
   */
  var arity: Int = 0

  override def withTag(newTypeTag: TypeTag): TlaConstDecl = {
    val ret = TlaConstDecl(name)(newTypeTag)
    ret.arity = this.arity
    ret
  }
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
 * <p>Note that the body is declared as a variable, which can be overwritten later. We need it to deal with INSTANCE.
 * Similarly, isRecursive is false by default, but it can be set to true during instantiation. </p>
 *
 * @param name
 *   operator name
 * @param formalParams
 *   formal parameters
 * @param body
 *   operator definition, that is a TLA+ expression that captures the operator definition
 */
case class TlaOperDecl(name: String, formalParams: List[OperParam], var body: TlaEx)(implicit typeTag: TypeTag)
    extends TlaDecl with Serializable {

  /**
   * Is the operator definition recursive? Similar to body, this is a variable that can be changed later.
   */
  var isRecursive: Boolean = false

  /**
   * Is the operator hidden from the modules that extend or instantiate its module? This matters only before flattening.
   */
  var isLocal: Boolean = false

  // Temporary solution, until #345 is resolved
  def copy(
      name: String = this.name,
      formalParams: List[OperParam] = this.formalParams,
      body: TlaEx = this.body,
    )(implicit copyTypeTag: TypeTag = typeTag): TlaOperDecl = {
    val ret = TlaOperDecl(name, formalParams, body)(copyTypeTag)
    ret.isRecursive = this.isRecursive
    ret.isLocal = this.isLocal
    ret
  }

  override def withTag(newTypeTag: TypeTag): TlaOperDecl = copy()(newTypeTag)
}

/**
 * <p>A THEOREM declaration, without the proof.</p>
 *
 * @param definedName
 *   optional theorem name, like T in `THEOREM T == Spec => []Inv`, or none, like in `THEOREM Spec => []Inv`
 * @param body
 *   theorem statement
 */
case class TlaTheoremDecl(definedName: Option[String], body: TlaEx)(implicit typeTag: TypeTag) extends TlaDecl {
  override val name: String = definedName.getOrElse("THEOREM" + body.ID)

  override def withTag(newTypeTag: TypeTag): TlaTheoremDecl = TlaTheoremDecl(definedName, body)(newTypeTag)
}
