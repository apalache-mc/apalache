package at.forsyte.apalache.tla.lir.transformations.standard

import at.forsyte.apalache.tla.lir.oper.TlaActionOper
import at.forsyte.apalache.tla.lir.transformations.{TlaExTransformation, TransformationTracker}
import at.forsyte.apalache.tla.lir.{LetInEx, NameEx, OperEx, TlaEx, TlaOperDecl, UsedNames}

/**
 * A reference implementation of an expression transformer. It expands the prime operator, that is, when it meets an
 * expression e', it propagates primes inside e.
 *
 * If e refers to an operator that is defined in LET-IN around e', we add a primed copy of this operator. For instance,
 * `LET a == x + 1 IN a' > a` becomes `LET a == x + 1 __primed_a == x' + 1 IN __primed_a > a`.
 *
 * @param stateVars
 *   state variables
 * @param tracker
 *   a transformation tracker
 */
class PrimePropagation(tracker: TransformationTracker, stateVars: Set[String]) extends TlaExTransformation {
  private val deepCopy = DeepCopy(tracker)

  /**
   * Propagate primes in the expression to the state variables. All names that are different from state variables and
   * LET-IN operators should subsume prime.
   *
   * @param expr
   *   an expression to propagate primes
   * @return
   *   the expression where primes are propagated to the level of state variables
   */
  override def apply(expr: TlaEx): TlaEx = propagate(Set.empty)(expr)

  // Propagate primes in an expression that is not primed itself. It may refer to the given LET-IN operators.
  private def propagate(operators: Set[String]): TlaExTransformation = tracker.trackEx {
    case OperEx(TlaActionOper.prime, e) =>
      addPrime(operators)(e)

    case ex @ OperEx(oper, args @ _*) =>
      OperEx(oper, args.map(propagate(operators)): _*)(ex.typeTag)

    // TODO: ENABLED and module instances need a special treatment

    case ex @ LetInEx(body, defs @ _*) =>
      val inner = operators ++ defs.map(_.name)
      val newBody = propagate(inner)(body)
      // A definition may refer to the definitions before it. Go backwards to find the primed copies that we need.
      val (newDefs, _) = defs.foldRight((List.empty[TlaOperDecl], UsedNames(newBody))) { case (d, (rest, used)) =>
        val original = tracker.trackOperDecl { _ => d.copy(body = propagate(inner)(d.body)) }(d)
        val primed = Option.when(used.contains(primedName(d.name))) {
          tracker.trackOperDecl { _ =>
            d.copy(name = primedName(d.name), body = addPrime(inner)(deepCopy.deepCopyEx(d.body)))
          }(d)
        }
        val versions = original :: primed.toList
        (versions ++ rest, used ++ versions.flatMap(UsedNames(_)))
      }
      if (defs == newDefs && body == newBody) ex
      else LetInEx(newBody, newDefs: _*)(ex.typeTag)

    case e => e
  }

  // Propagate primes in an expression that is primed. The given LET-IN operators are defined outside of this expression.
  private def addPrime(operators: Set[String]): TlaExTransformation = tracker.trackEx {
    case OperEx(TlaActionOper.prime, e) =>
      addPrime(operators)(e)

    case nameEx @ NameEx(name) if stateVars.contains(name) =>
      OperEx(TlaActionOper.prime, nameEx)(nameEx.typeTag)

    case nameEx @ NameEx(name) if operators.contains(name) =>
      NameEx(primedName(name))(nameEx.typeTag)

    case ex @ OperEx(oper, args @ _*) =>
      OperEx(oper, args.map(addPrime(operators)): _*)(ex.typeTag)

    case ex @ LetInEx(body, defs @ _*) =>
      val newDefs = defs.map(tracker.trackOperDecl { d => d.copy(body = addPrime(operators)(d.body)) })
      LetInEx(addPrime(operators)(body), newDefs: _*)(ex.typeTag)

    case e => e
  }

  private def primedName(name: String): String = "__primed_" + name
}
