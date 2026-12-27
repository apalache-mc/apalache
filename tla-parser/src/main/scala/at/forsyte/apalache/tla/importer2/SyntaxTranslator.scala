package at.forsyte.apalache.tla.importer2

import at.forsyte.apalache.tla.imp.SanyImporterException
import at.forsyte.apalache.tla.lir.UntypedPredefs._
import at.forsyte.apalache.tla.lir._
import at.forsyte.apalache.tla.lir.oper._
import tla2sany.semantic._

/**
 * Translate the TLA+ operators that have special syntax: CASE, EXCEPT, records, functions, and quantifiers.
 *
 * @param exprTranslator
 *   the translator of the arguments
 *
 * @author
 *   Igor Konnov
 */
class SyntaxTranslator(exprTranslator: ExprTranslator) {
  import exprTranslator.{translate => translateExpr}

  def translate(node: OpApplNode): TlaEx =
    node.getOperator.getName.toString match {
      case "$Case" =>
        // SANY represents OTHER with null
        val (others, options) = node.getArgs.toSeq.map(asPair).partition { case (guard, _) => guard == null }
        val translated = translatePairs(options)
        others.headOption match {
          case None             => OperEx(TlaControlOper.caseNoOther, translated: _*)
          case Some((_, other)) => OperEx(TlaControlOper.caseWithOther, translateExpr(other) +: translated: _*)
        }

      case "$Except" =>
        // For example, consider [f EXCEPT ![e1] = e2, ![e3][e4] = e5].
        // The indices are tuples, e.g., <<e1>> and <<e3, e4>>.
        val pairs = node.getArgs.toSeq.tail.map(asPair)
        OperEx(TlaFunOper.except, translateExpr(node.getArgs.head) +: translatePairs(pairs): _*)

      case "$RcdConstructor" => OperEx(TlaFunOper.rec, translatePairs(node.getArgs.toSeq.map(asPair)): _*)
      case "$SetOfRcds"      => OperEx(TlaSetOper.recSet, translatePairs(node.getArgs.toSeq.map(asPair)): _*)

      // a non-recursive function definition is just a function constructor
      case "$FcnConstructor" | "$NonRecursiveFcnSpec" => translateComprehension(TlaFunOper.funDef, node)
      case "$RecursiveFcnSpec"                        => translateComprehension(TlaFunOper.recFunDef, node)
      case "$SetOfAll"                                => translateComprehension(TlaSetOper.map, node)

      case "$Nop" =>
        // SANY has replaced the name of a subexpression, e.g., A!2, with the subexpression itself
        exprTranslator.translateSubexpression(node.getArgs.head)

      case "$BoundedChoose"   => translateQuantifier(TlaOper.chooseBounded, node)
      case "$BoundedExists"   => translateQuantifier(TlaBoolOper.exists, node)
      case "$BoundedForall"   => translateQuantifier(TlaBoolOper.forall, node)
      case "$TemporalExists"  => translateQuantifier(TlaTempOper.EE, node)
      case "$TemporalForall"  => translateQuantifier(TlaTempOper.AA, node)
      case "$UnboundedChoose" => translateQuantifier(TlaOper.chooseUnbounded, node)
      case "$UnboundedExists" => translateQuantifier(TlaBoolOper.existsUnbounded, node)
      case "$UnboundedForall" => translateQuantifier(TlaBoolOper.forallUnbounded, node)
      case "$SubsetOf"        => translateQuantifier(TlaSetOper.filter, node)

      case opcode => throw new SanyImporterException("Unsupported operator: " + opcode)
    }

  // Unlike TLA tools, we unfold quantified expressions. For example,
  // \E u \in V, x, y \in S, <<z, w>> \in R: P becomes:
  //   \E u \in V: \E x \in S: \E y \in S: \E <<z, w>> \in R: P
  private def translateQuantifier(op: TlaOper, node: OpApplNode): TlaEx = {
    val body = translateExpr(node.getArgs.head)
    if (node.getUnbdedQuantSymbols != null) {
      // SANY does not mark the tuple in CHOOSE <<x, y>>: P, but this is the only way to have several variables in CHOOSE
      val isTuple = op == TlaOper.chooseUnbounded && node.getUnbdedQuantSymbols.length > 1
      val patterns = translatePatterns(node.getUnbdedQuantSymbols.toSeq, isTuple)
      patterns.foldRight(body) { (x, inner) => OperEx(op, x, inner) }
    } else {
      translateRanges(node).foldRight(body) { case ((x, set), inner) => OperEx(op, x, set, inner) }
    }
  }

  // translate a function constructor [ x \in X |-> e ] or a set comprehension { e: x \in X }
  private def translateComprehension(op: TlaOper, node: OpApplNode): TlaEx = {
    val ranges = translateRanges(node).flatMap { case (x, set) => Seq(x, set) }
    OperEx(op, translateExpr(node.getArgs.head) +: ranges: _*)
  }

  // Translate the bound variables and their sets, e.g., u \in V, x, y \in S, <<z, w>> \in R gives us the pairs
  // (u, V), (x, S), (y, S), (<<z, w>>, R).
  private def translateRanges(node: OpApplNode): Seq[(TlaEx, TlaEx)] =
    node.getBdedQuantSymbolLists.toSeq.zip(node.getBdedQuantBounds).zip(node.isBdedQuantATuple).flatMap {
      case ((variables, set), isTuple) => translatePatterns(variables.toSeq, isTuple).map(_ -> translateExpr(set))
    }

  private def translatePatterns(variables: Seq[FormalParamNode], isTuple: Boolean): Seq[TlaEx] = {
    val names = variables.map(x => NameEx(exprTranslator.nameOf(x)))
    if (isTuple) Seq(OperEx(TlaFunOper.tuple, names: _*)) else names
  }

  private def asPair(node: ExprOrOpArgNode): (ExprOrOpArgNode, ExprOrOpArgNode) = node match {
    case pair: OpApplNode if pair.getOperator.getName.toString == "$Pair" => (pair.getArgs()(0), pair.getArgs()(1))
    case _ => throw new SanyImporterException("Expected a pair, found: " + node)
  }

  // translate the pairs (a, b), (c, d) to a, b, c, d
  private def translatePairs(pairs: Seq[(ExprOrOpArgNode, ExprOrOpArgNode)]): Seq[TlaEx] =
    pairs.flatMap { case (left, right) => Seq(translateExpr(left), translateExpr(right)) }
}
