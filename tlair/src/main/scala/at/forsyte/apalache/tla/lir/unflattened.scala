package at.forsyte.apalache.tla.lir

import at.forsyte.apalache.tla.lir.oper.TlaModuleOper
import at.forsyte.apalache.tla.lir.values.TlaStr

/*
 The declarations in this file belong to the unflattened IR, which mirrors the modules as the user wrote them. The parser
 produces it, and `ModuleFlattener` inlines all other modules into the root module. The passes after the parser never see
 these declarations.

 The unflattened IR also uses:
  - `TlaModule.extendsModules` and `TlaOperDecl.isLocal`,
  - the names of instantiated operators, such as NameEx("I!Op"), and `TlaModuleOper.select` for I(x)!Op,
  - NameEx("@") inside EXCEPT.
 */

/**
 * An instance `I(p) == INSTANCE M WITH x <- e` or an unnamed `INSTANCE M WITH x <- e`. For an instance inside LET-IN,
 * see [[LetInstance]].
 *
 * @param definedName
 *   the optional instance name: `I` in `I == INSTANCE M`, or absent in `INSTANCE M`
 * @param formalParams
 *   the instance parameters, like `p` in `I(p) == INSTANCE M`
 * @param moduleName
 *   the name of the instantiated module
 * @param substitutions
 *   the pairs of x and e for each constant and variable in M, including implicit pairs added by TLA+, such as `x <- x`.
 * @param isLocal
 *   whether the instance is LOCAL
 */
case class TlaInstanceDecl(
    definedName: Option[String],
    formalParams: List[OperParam],
    moduleName: String,
    substitutions: Seq[(String, TlaEx)],
    isLocal: Boolean = false,
  )(implicit typeTag: TypeTag)
    extends TlaDecl {
  override val name: String = definedName.getOrElse("INSTANCE" + ID)

  override def withTag(newTypeTag: TypeTag): TlaInstanceDecl = copy()(newTypeTag)
}

/**
 * A module that is defined inside another module.
 */
case class TlaInnerModuleDecl(module: TlaModule)(implicit typeTag: TypeTag) extends TlaDecl {
  override def name: String = module.name

  override def withTag(newTypeTag: TypeTag): TlaInnerModuleDecl = copy()(newTypeTag)
}

/**
 * LET-IN contains only operator declarations. Hence, `LET I(p) == INSTANCE M WITH x <- e IN ...` is represented with
 * the operator `I(p) == INSTANCE("M", "x", e)`. This object converts between this representation and
 * [[TlaInstanceDecl]].
 *
 * TLA+ does not allow unnamed instances in LET-IN. In our IR, `LET INSTANCE M WITH x <- e IN f` represents the
 * expression `f` from module M, including its LOCAL operators. This representation stands for the name of a
 * subexpression, such as I!A!2.
 */
object LetInstance {
  // no operator can have this name, as it is a reserved word
  private val noName = "INSTANCE"

  def apply(instance: TlaInstanceDecl): TlaOperDecl = {
    implicit val typeTag: TypeTag = instance.typeTag
    val args = instance.substitutions.flatMap { case (name, ex) => Seq(ValEx(TlaStr(name)), ex) }
    val body = OperEx(TlaModuleOper.instance, ValEx(TlaStr(instance.moduleName)) +: args: _*)
    TlaOperDecl(instance.definedName.getOrElse(noName), instance.formalParams, body)
  }

  def unapply(decl: TlaOperDecl): Option[TlaInstanceDecl] = decl.body match {
    case OperEx(TlaModuleOper.instance, ValEx(TlaStr(moduleName)), args @ _*) =>
      val substitutions = args.grouped(2).collect { case Seq(ValEx(TlaStr(name)), ex) => name -> ex }
      val definedName = Some(decl.name).filter(_ != noName)
      Some(TlaInstanceDecl(definedName, decl.formalParams, moduleName, substitutions.toSeq)(decl.typeTag))

    case _ => None
  }
}
