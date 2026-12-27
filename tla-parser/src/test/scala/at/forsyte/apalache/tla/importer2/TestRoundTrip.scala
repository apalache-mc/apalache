package at.forsyte.apalache.tla.importer2

import at.forsyte.apalache.io.annotations.store.createAnnotationStore
import at.forsyte.apalache.tla.imp.{SanyException, SanyLoader}
import at.forsyte.apalache.tla.lir.src.SourceStore
import org.junit.runner.RunWith
import org.scalatest.funsuite.AnyFunSuite
import org.scalatestplus.junit.JUnitRunner

import java.io.File
import java.nio.file.Files
import scala.io.Source

/**
 * If we parse a specification, print it, and parse it again, we should obtain the same specification.
 */
@RunWith(classOf[JUnitRunner])
class TestRoundTrip extends AnyFunSuite {
  // This specification has A == INSTANCE Apalache. We print A!SetAsFun(S) as SetAsFun(S), which is not defined.
  private val notPrintable = Set("TestSequencesExt.tla")

  // We print the names of subexpressions, e.g., I!A!2, as the subexpressions themselves. We substitute the constants and
  // variables of the instance, whereas SANY does not, so its XML is different.
  private val differentXml = Set("FormulaRefs.tla")

  // SANY rejects these files
  private val invalid = Set(
      "Bug3400.tla",
      "FoldDefined.tla",
      "NonFoldDefined.tla",
      "typing1.tla",
      "y2k_09_OutTransition.tla",
  )

  test("specifications in test/tla") {
    val files = new File(System.getenv("APALACHE_HOME"), "test/tla").listFiles().filter(_.getName.endsWith(".tla"))
    assert(files.length > 200)
    files.sortBy(_.getName).filterNot(f => notPrintable.contains(f.getName)).foreach { file =>
      withClue(file.getName + ": ") {
        if (invalid.contains(file.getName)) {
          assertThrows[SanyException](RoundTrip.findDifferences(file))
        } else {
          assert(RoundTrip.findDifferences(file, compareXml = !differentXml.contains(file.getName)).isEmpty)
        }
      }
    }
  }

  // The declarations as printed, ignoring spaces and line breaks
  private val declarations: Seq[(String, Seq[String])] = Seq(
      "declarations" -> Seq(
          "CONSTANT N",
          "CONSTANT Op(_, _)",
          "CONSTANT _ ++ _",
          "VARIABLE z",
          "ASSUME c > 0",
          "ASSUME Positive == c > 0",
          "THEOREM c = c",
          "THEOREM Reflexive == c = c",
          "THEOREM ASSUME NEW k \\in Int, NEW STATE P, NEW Q(_), k > 0 PROVE Q(k) => P",
      ),
      "definitions" -> Seq(
          "A == 1",
          "A(p, q) == p + q",
          "A(P(_, _), q) == P(q, q)",
          "LOCAL A == 1",
          "p ++ q == p + q",
          "p ^+ == p",
          "RECURSIVE A(_) A(p) == IF p = 0 THEN 0 ELSE A(p - 1)",
          "RECURSIVE A(_) RECURSIVE B(_) A(p) == B(p) B(p) == A(p)",
          "fun[i \\in S] == IF i = 0 THEN 0 ELSE fun[i - 1]",
      ),
      "literals" -> Seq(
          "A == <<1, -1, \"a\", TRUE, FALSE, BOOLEAN, STRING, Int, Nat, 1.50>>",
          "A == \"a\\\\b \\\"c\\\" \\n\"",
      ),
      "logic" -> Seq(
          "A == ~x /\\ y",
          "A == x /\\ y /\\ x",
          "A == (x \\/ y) /\\ x",
          "A ==\n  /\\ x\n  /\\ y\n  /\\ x",
          "A ==\n  /\\ x\n  /\\ \\/ y\n     \\/ x\n     \\/ y\n  /\\ x",
          "A == /\\ x",
          "A == x => y",
          "A == x <=> y => x",
          "A == \\E i \\in S: i = x",
          "A == \\A <<i, j>> \\in S: i = j",
          "A == \\A i : i = x",
          "A == CHOOSE i \\in S: i = x",
          "A == CHOOSE <<i, j>> : i = j",
          "A == x /\\ (\\E i \\in S: i = x) /\\ y",
      ),
      "arithmetic" -> Seq(
          "A == x + y - 1",
          "A == x - (y - 1)",
          "A == (x + 1) * y ^ 2",
          "A == -x + y",
          "A == x \\div y = x % y",
          "A == x .. y",
          "A == x <= y /\\ x >= y /\\ x < y /\\ x > y /\\ x /= y",
      ),
      "sets" -> Seq(
          "A == {}",
          "A == { 1, 2, 3 }",
          "A == {(x \\in S)}",
          "A == { i \\in S: i > 1 }",
          "A == { (i \\in S): i \\in S }",
          "A == { i + j: i \\in S, j \\in S }",
          "A == (S \\union S) \\ S",
          "A == S \\X S \\X S",
          "A == (S \\X S) \\X S",
          "A == SUBSET (S \\X S)",
          "A == SUBSET UNION S",
          "A == S \\subseteq S /\\ x \\notin S",
      ),
      "functions" -> Seq(
          "A == x[1][y, 2]",
          "A == [ i \\in S |-> i ]",
          "A == [ i \\in S, j \\in S |-> i ]",
          "A == [ <<i, j>> \\in S |-> i ]",
          "A == [S -> S]",
          "A == [ x EXCEPT ![1][2] = @ + 1, !.f = 3, ![1, 2] = 4 ]",
          "A == DOMAIN x",
          "A == [a |-> 1, b |-> 2].a",
          "A == [a: S, b: S]",
          "A == x[\"a b\"]",
          "A == <<>> \\o <<1, 2>>",
      ),
      "control" -> Seq(
          "A == IF x THEN y ELSE 1",
          "A == (IF x THEN y ELSE 1) + 2",
          "A == CASE x -> 1 [] y -> 2",
          "A == CASE x -> (IF y THEN 1 ELSE 2) [] OTHER -> 3",
          "A == LET B == 1 IN B",
          "A == LET B(i) == i C == 2 IN B(C)",
          "A == LET fun[i \\in S] == fun[i] IN fun[1]",
          "A == x + (LET B == 1 IN B)",
          "A == \\E i \\in S: lab(i) :: i = x",
      ),
      "actions and temporal logic" -> Seq(
          "A == x' = x + 1 /\\ UNCHANGED y",
          "A == ENABLED (x' = 1)",
          "A == [x' = 1]_x",
          "A == <<x' = 1>>_<<x, y>>",
          "A == [][x' = 1]_<<x, y>>",
          "A == WF_x(x' = 1) /\\ SF_<<x, y>>(x' = 1)",
          "A == <>[](x = 1) /\\ (x = 1 ~> x = 2)",
          "A == \\EE v : [](v = x)",
      ),
      "operators as arguments" -> Seq(
          "A(F(_, _)) == F(1, 2) B == A(LAMBDA p, q: p + q)",
          "A(F(_, _)) == F(1, 2) B == A( + )",
          "A(F(_, _), p) == F(p, 2) B == A(+, 1)",
          "A(F(_, _)) == F(1, 2) B(p, q) == p C == A(B)",
      ),
  )

  for ((construct, texts) <- declarations; text <- texts) {
    test(s"$construct: $text") {
      val module =
        s"""---- MODULE Test ----
           |EXTENDS Reals, Sequences
           |CONSTANT c
           |CONSTANT S
           |VARIABLE x
           |VARIABLE y
           |$text
           |====
           |""".stripMargin
      assertSameText(module)
    }
  }

  test("unary minus") {
    assertSameText("---- MODULE Test ----\nEXTENDS Naturals\n-. p == 0 - p\nA == -(-2)\n====\n")
  }

  test("instances") {
    assertSameText("""---- MODULE Test ----
        |EXTENDS Integers
        |---- MODULE Inner ----
        |CONSTANT N
        |VARIABLE v
        |A(i) == i + N + v
        |i ++ j == i
        |====
        |VARIABLE v
        |VARIABLE w
        |I == INSTANCE Inner WITH N <- 3
        |P(N) == INSTANCE Inner WITH v <- w
        |B == I!A(1) + P(5)!A(2) + P(5)!++(3, 4)
        |C == LET Q(N) == INSTANCE Inner IN Q(1)!A(2)
        |---- MODULE Outer ----
        |VARIABLE z
        |K(u) == INSTANCE Inner WITH v <- z, N <- u
        |LOCAL INSTANCE Integers
        |====
        |O(u) == INSTANCE Outer WITH z <- u
        |D == O(1)!K(2)!A(3)
        |LOCAL INSTANCE Inner WITH N <- 3
        |====
        |""".stripMargin)
  }

  test("type annotations") {
    val text =
      """---- MODULE Test ----
        |CONSTANT
        |  (*
        |    @type: Int;
        |  *)
        |  N
        |
        |VARIABLE
        |  (*
        |    @type: Set(Int);
        |  *)
        |  x
        |
        |(*
        |  @type: Int => Int;
        |*)
        |A(p) == LET
        |  (*
        |    @type: () => Int;
        |  *)
        |  B == p IN B
        |====
        |""".stripMargin
    assertResult(withoutSpaces(text))(withoutSpaces(parseAndPrint(text)))
  }

  test("the comparison finds a wrong operator and a captured name") {
    def normalize(body: String): Seq[String] = {
      val text = s"---- MODULE Test ----\nCONSTANTS S, a\n$body\n===="
      val (name, modules) =
        new SanyLoader(new ModuleResolver(_)).loadFromSource(Source.fromString(text), Nil)(SanyXml(_))
      modules(name)
    }

    assert(normalize("A == S \\cup S") == normalize("A == (S \\union S)"))
    assert(normalize("A == \\E x, y \\in S: x = y") == normalize("A == \\E x \\in S: \\E y \\in S: x = y"))
    assert(normalize("A == S \\cup S") != normalize("A == S \\cap S"))
    assert(normalize("A(x) == \\E y \\in S: x = y") != normalize("A(x) == \\E y \\in S: y = x"))
    assert(normalize("B == a A == LET C == a IN B") != normalize("B == a A == LET C == a IN C"))
  }

  // the printer has its own format, so we compare the texts without spaces and dashes
  private def assertSameText(text: String): Unit =
    assertResult(withoutSpaces(text))(withoutSpaces(parseAndPrint(text)))

  private def withoutSpaces(text: String): String =
    text.replaceAll("\\s+", "").replaceAll("-{4,}", "----").replaceAll("={4,}", "====")

  private def parseAndPrint(text: String): String = {
    val store = createAnnotationStore()
    val (name, modules) = new SanyImporter(new SourceStore, store).loadFromSource(Source.fromString(text))
    val file = Files.createTempFile("Test", ".tla")
    try {
      RoundTrip.print(file, store, modules(name))
      Files.readString(file)
    } finally {
      Files.delete(file)
    }
  }
}
