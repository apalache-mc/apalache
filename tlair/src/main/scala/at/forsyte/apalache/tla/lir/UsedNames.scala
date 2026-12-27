package at.forsyte.apalache.tla.lir

/**
 * Collect all names that occur in an expression, including the names of bound variables and operators in LET-IN.
 */
object UsedNames {
  def apply(decl: TlaDecl): Set[String] = decl match {
    case TlaOperDecl(_, _, body)    => apply(body)
    case TlaAssumeDecl(_, body)     => apply(body)
    case TlaTheoremDecl(_, body)    => apply(body)
    case instance: TlaInstanceDecl  => instance.substitutions.flatMap { case (_, ex) => apply(ex) }.toSet
    case TlaInnerModuleDecl(module) => module.declarations.flatMap(apply(_: TlaDecl)).toSet
    case _                          => Set.empty
  }

  def apply(ex: TlaEx): Set[String] = ex match {
    case NameEx(name)              => Set(name)
    case OperEx(_, args @ _*)      => args.flatMap(apply).toSet
    case LetInEx(body, decls @ _*) =>
      apply(body) ++ decls.flatMap(d => apply(d.body) ++ d.formalParams.map(_.name) + d.name)
    case _ => Set.empty
  }
}
