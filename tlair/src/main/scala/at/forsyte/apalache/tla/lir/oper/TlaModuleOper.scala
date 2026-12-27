package at.forsyte.apalache.tla.lir.oper

/**
 * The operators that deal with INSTANCE. They appear only in the unflattened IR, see [[TlaInstanceDecl]].
 */
abstract class TlaModuleOper extends TlaOper {
  override def interpretation: Interpretation.Value = Interpretation.Predefined
  override def precedence: (Int, Int) = (160, 160) // as the function application
}

object TlaModuleOper {

  /**
   * INSTANCE M WITH x <- e inside LET-IN. The arguments are the module name, followed by the pairs of a name and an
   * expression: "M", "x", e.
   */
  object instance extends TlaModuleOper {
    override val name: String = "INSTANCE"
    override val arity: OperArity = AnyOddArity()
  }

  /**
   * I(x)!Op, where I is an instance with parameters. The arguments are the instance name, the instance arguments, and
   * the name in the instance: I, x, Op. For nested instances, e.g., I(x)!J!Op, the first argument is I(x)!J.
   *
   * An operator of an instance without parameters is just a name, e.g., NameEx("I!Op").
   */
  object select extends TlaModuleOper {
    override val name: String = "INSTANCE_SELECT"
    override val arity: OperArity = MinimalArity(2)
  }
}
