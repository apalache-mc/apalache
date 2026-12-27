package at.forsyte.apalache.tla.lir.oper

/**
 * The operators that appear only in theorems.
 */
abstract class TlaTheoremOper extends TlaOper {
  override def interpretation: Interpretation.Value = Interpretation.Predefined
  override def precedence: (Int, Int) = (0, 0)
}

object TlaTheoremOper {

  /**
   * ASSUME A, B PROVE C. The arguments are the assumptions, followed by the goal: A, B, C.
   */
  object assumeProve extends TlaTheoremOper {
    override val name: String = "ASSUME_PROVE"
    override val arity: OperArity = MinimalArity(1)
  }

  /**
   * NEW CONSTANT x \in S, which declares a name in an assumption. The arguments are the kind of the declaration
   * (CONSTANT, VARIABLE, STATE, ACTION, or TEMPORAL), the name, its arity, and optionally the set.
   */
  object declare extends TlaTheoremOper {
    override val name: String = "NEW"
    override val arity: OperArity = MinimalArity(3)
  }
}
