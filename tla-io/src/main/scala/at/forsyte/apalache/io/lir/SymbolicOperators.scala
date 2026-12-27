package at.forsyte.apalache.io.lir

/**
 * The operators that users define with symbols instead of identifiers, e.g., `a ++ b == ...`. For every operator, we
 * have its precedence range from Table 6 of Specifying Systems, multiplied by 10. The names are as in SANY, which, for
 * instance, replaces `\cup` with `\union`.
 */
object SymbolicOperators {
  type Precedence = (Int, Int)

  val infix: Map[String, Precedence] = table(
      (10, 10) -> "=>",
      (20, 20) -> "~> \\equiv -+->",
      (30, 30) -> "\\land \\lor",
      (50, 50) -> "= /= \\subseteq \\in \\notin < \\leq > \\geq |- |= -| =| := ::= \\prec \\succ \\preceq \\succeq",
      (50, 50) -> "\\sim \\simeq \\ll \\gg \\asymp \\subset \\supset \\supseteq \\approx \\cong \\doteq \\propto",
      (50, 50) -> "\\sqsubset \\sqsubseteq \\sqsupset \\sqsupseteq",
      (50, 140) -> "\\cdot",
      (60, 60) -> "@@",
      (70, 70) -> "<: :>",
      (80, 80) -> "\\intersect \\union \\",
      (90, 90) -> "... ..",
      (90, 130) -> "$$ $ ?? ## !! \\uplus \\sqcap \\sqcup",
      (90, 140) -> "\\wr",
      (100, 100) -> "+ ++ \\oplus",
      (100, 110) -> "| || % %%",
      (110, 110) -> "- -- \\ominus",
      (130, 130) -> "* && & ** \\odot \\otimes \\star \\o \\bigcirc \\bullet / // \\oslash \\div",
      (140, 140) -> "^ ^^",
  )

  val prefix: Map[String, Precedence] = table((120, 120) -> "-.")

  val postfix: Map[String, Precedence] = table((150, 150) -> "^+ ^* ^#")

  /** The infix operators, for which a + b + c is (a + b) + c. */
  val leftAssociative: Set[String] = Set(
      "/\\",
      "\\/",
      "@@",
      "\\intersect",
      "\\union",
      "+",
      "++",
      "-",
      "--",
      "*",
      "**",
      "\\o",
      "\\oplus",
      "\\ominus",
  )

  def contains(name: String): Boolean = infix.contains(name) || prefix.contains(name) || postfix.contains(name)

  private def table(rows: (Precedence, String)*): Map[String, Precedence] =
    rows.flatMap { case (precedence, names) => names.split(" ").map(_ -> precedence) }.toMap
}
