package at.forsyte.apalache.tla.imp

import tla2sany.semantic.{FormalParamNode, OpApplNode}

/** Internal helpers for the binding constructs in SANY operator applications. */
private[imp] object SanyBinding {

  /**
   * Return the SANY nodes that introduce bindings in an operator application.
   *
   * For the quantified operators (`$Bounded...`, `$Unbounded...`, and `$Temporal...`, covering `\E`, `\A`, `CHOOSE`,
   * and their temporal variants), these are the quantified variables. For the function and set constructors
   * (`$FcnConstructor`, `$NonRecursiveFcnSpec`, `$RecursiveFcnSpec`, `$SetOfAll`, and `$SubsetOf`), these are the
   * variables bound by function definitions, set comprehensions, and filters. For `$RecursiveFcnSpec`, SANY also
   * exposes the recursive function name through this metadata; `OpDefTranslator` handles that name separately.
   *
   * Bounded variables are flattened from SANY's groups, which share domains or form tuples. Domain expressions and
   * tuple flags are not included. Ordinary operator parameters come from `OpDefNode.getParams`, not from this helper.
   * SANY returns null for either array when the node has no binders of that kind.
   */
  def binders(node: OpApplNode): List[FormalParamNode] = {
    val unbounded = Option(node.getUnbdedQuantSymbols).map(_.toList).getOrElse(Nil)
    val bounded = Option(node.getBdedQuantSymbolLists).map(_.toList.flatMap(_.toList)).getOrElse(Nil)
    unbounded ++ bounded
  }
}
