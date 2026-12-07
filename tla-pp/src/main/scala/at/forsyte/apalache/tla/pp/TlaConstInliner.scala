package at.forsyte.apalache.tla.pp

import at.forsyte.apalache.tla.lir.oper.{TlaBoolOper, TlaOper}
import at.forsyte.apalache.tla.lir._
import at.forsyte.apalache.tla.lir.transformations.{TlaExTransformation, TransformationTracker}
import at.forsyte.apalache.tla.lir.transformations.standard.IncrementalRenaming

/**
 * Replaces primitive-valued constants initialized in ConstInit with the values they hold.
 *
 * @param tracker
 *   a `TransformationTracker`
 * @param constants
 *   the module constant's names
 */
class TlaConstInliner(tracker: TransformationTracker, constants: Set[String]) {

  type valMap = Map[String, ValEx]

  /** Extend `initial` with bindings of the form `C = literal` asserted by `ConstInit` or one of its conjuncts. */
  def buildConstMap(initial: valMap)(ex: TlaEx): valMap = {
    // A nullary operator can supply either the equality or its literal value.
    val inliner = new Inliner(tracker, new IncrementalRenaming(tracker), keepNullaryMono = false)
    collectConstMap(initial)(inliner.transformEx(ex))
  }

  private def collectConstMap(initial: valMap)(ex: TlaEx): valMap = ex match {
    case OperEx(TlaOper.eq, NameEx(c), v: ValEx) if constants.contains(c) =>
      initial.get(c) match {
        case None         => initial + (c -> v)
        case Some(mapVal) =>
          if (mapVal != v)
            throw new TlaInputError(s"Constant $c has multiple initializations: $v and $mapVal.")
          else
            initial
      }
    case OperEx(TlaBoolOper.and, args @ _*) =>
      args.foldLeft(initial) { case (m, arg) =>
        collectConstMap(m)(arg)
      }

    case LetInEx(body, _*) =>
      // Only the body of a LET expression must hold here.
      collectConstMap(initial)(body)
    case _ =>
      initial
  }

  /**
   * Returns a `TlaExTransformation` that replaces constant references with constant values from `constValMap`.
   *
   * @param constValMap
   *   a [[valMap]] from constant names to TLA+ values (e.g., constructed by [[buildConstMap]])
   * @return
   *   the inlining `TlaExTransformation`
   */
  def replaceConstWithValue(constValMap: valMap): TlaExTransformation = tracker.trackEx {
    case ex @ NameEx(c) if constants.contains(c) =>
      constValMap.get(c) match {
        case None    => ex
        case Some(v) => ValEx(v.value)(v.typeTag)
      }

    case ex @ OperEx(op, args @ _*) =>
      val newArgs = args.map(replaceConstWithValue(constValMap))
      if (args == newArgs) ex else OperEx(op, newArgs: _*)(ex.typeTag)

    case ex @ LetInEx(body, defs @ _*) =>
      val tr = replaceConstWithValue(constValMap)
      val newDefs = defs.map(tracker.trackOperDecl { d => d.copy(body = tr(d.body)) })
      val newBody = tr(body)
      if (defs == newDefs && body == newBody) ex else LetInEx(newBody, newDefs: _*)(ex.typeTag)

    case ex => ex
  }

}

object TlaConstInliner {

  /**
   * Replaces primitive-valued constants initialized in ConstInit with the values they hold.
   *
   * @param tracker
   *   a `TlaExTransformation`
   * @param constants
   *   the module constant's names
   */
  def apply(tracker: TransformationTracker, constants: Set[String]): TlaConstInliner =
    new TlaConstInliner(tracker, constants)
}
