package at.forsyte.apalache.tla.importer2

import at.forsyte.apalache.tla.lir.{OperParam, UID}

/**
 * An operator that has a name in the flat module.
 *
 * @param name
 *   its name in the flat module
 * @param operator
 *   the original operator
 * @param instanceParams
 *   the parameters of the instances, e.g., `x` for `I(x)!Op(y)`. They go before the operator parameters.
 */
case class Definition(name: String, operator: Operator, instanceParams: Seq[OperParam] = Seq())

/**
 * The names available at a particular point in the flat module.
 *
 * @param names
 *   all names that are in use, including the bound variables and the operator parameters
 * @param definitions
 *   the operators that are defined at this place
 */
case class Scope(names: Set[String] = Set.empty, definitions: Map[(UID, List[UID]), Definition] = Map.empty) {

  /**
   * Add new names. When flattening modules, replace any names already in use with fresh ones, as TLA+ forbids shadowing
   * within a module.
   */
  def addNames(newNames: Seq[String]): (Scope, Seq[String]) =
    newNames.foldLeft((this, Seq.empty[String])) { case ((scope, added), name) =>
      val candidates = name +: LazyList.from(1).map(i => s"${name}_$i")
      // LAMBDA is not a name in TLA+, so it cannot clash
      val fresh = candidates.find(n => n == "LAMBDA" || !scope.names.contains(n)).get
      (scope.copy(names = scope.names + fresh), added :+ fresh)
    }

  def addDefinitions(newDefinitions: Seq[Definition]): Scope =
    // if several definitions have the same meaning, refer to the first one
    copy(definitions = definitions ++ newDefinitions.reverse.map(d => d.operator.id -> d))
}
