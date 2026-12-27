package at.forsyte.apalache.tla.importer2

import at.forsyte.apalache.io.annotations.store.createAnnotationStore
import at.forsyte.apalache.io.lir.{PrettyWriter, TextLayout}
import at.forsyte.apalache.tla.lir.src.SourceStore
import org.junit.runner.RunWith
import org.scalatest.funsuite.AnyFunSuite
import org.scalatestplus.junit.JUnitRunner

import java.io.{PrintWriter, StringWriter}
import scala.io.Source

/**
 * Tests for the expressions that [[SanyImporter]] does not translate one to one. For the other expressions, see
 * [[TestRoundTrip]].
 */
@RunWith(classOf[JUnitRunner])
class TestSanyImporter extends AnyFunSuite {

  // ------- Built-in operators -------

  test("built-in operators and values of a named instance") {
    assertImported("""---- MODULE Root ----
        |S == INSTANCE Sequences
        |I == INSTANCE Integers
        |A(q) == <<S!Len(q), I!+(1, 2), I!-.(1), I!Nat, I!Int>>
        |B(q) == LET S2 == INSTANCE Sequences IN S2!Len(q)
        |====""")("""S == INSTANCE Sequences
        |I == INSTANCE Integers
        |A(q) == <<Len(q), 1 + 2, -1, Nat, Int>>
        |B(q) == LET S2 == INSTANCE Sequences IN Len(q)""")
  }

  test("built-in operators of an instance with parameters and of a nested instance") {
    assertImported(
        """---- MODULE M ----
          |EXTENDS Sequences
          |CONSTANT N
          |S == INSTANCE Sequences
          |====""",
        """---- MODULE Root ----
          |P(N) == INSTANCE M
          |A(q) == <<P(1)!Append(q, 2), P(1)!S!Append(q, 2)>>
          |====""",
    )("""P(N) == INSTANCE M
        |A(q) == <<Append(q, 2), Append(q, 2)>>""")
  }

  test("the other operators of an instantiated library module and operators as arguments keep their names") {
    assertImported("""---- MODULE Root ----
        |S == INSTANCE Sequences
        |A(F(_)) == F(<<1>>)
        |B(q, G(_)) == S!SelectSeq(q, G)
        |C == A(S!Len)
        |====""")("""S == INSTANCE Sequences
        |A(F(_)) == F(<<1>>)
        |B(q, G(_)) == S!SelectSeq(q, G)
        |C == A(S!Len)""")
  }

  // ------- Names of subexpressions -------

  test("the name of a subexpression in the same module") {
    assertImported("""---- MODULE Root ----
        |K == 3
        |A(x) == <<x, K>>
        |B == <<A(1)!1, A(1)!2>>
        |====""")("""K == 3
        |A(x) == <<x, K>>
        |B == <<LET Subexpression(x) == x IN Subexpression(1), LET Subexpression(x) == K IN Subexpression(1)>>""")
  }

  test("constants and variables are replaced as in INSTANCE") {
    assertImported(
        """---- MODULE M ----
          |EXTENDS Integers
          |VARIABLE u
          |CONSTANT C
          |A == u' = u /\ u < C
          |====""",
        """---- MODULE Root ----
          |VARIABLE x
          |I == INSTANCE M WITH u <- x, C <- 5
          |B == <<I!A!1, I!A!2>>
          |====""",
    )("""VARIABLE x
        |I == INSTANCE M WITH u <- x, C <- 5
        |B == <<x' = x, x < 5>>""")
  }

  test("constant operators are replaced as in INSTANCE") {
    assertImported(
        """---- MODULE M ----
          |CONSTANTS F(_), G(_), H(_)
          |A == <<F(1), G(2), H({3})>>
          |====""",
        """---- MODULE Root ----
          |Id(x) == x
          |I == INSTANCE M WITH F <- Id, G <- LAMBDA x: x = 1, H <- UNION
          |B == <<I!A!1, I!A!2, I!A!3>>
          |====""",
    )("""Id(x) == x
        |I == INSTANCE M WITH F <- Id, G <- LAMBDA x: x = 1, H <- UNION
        |B == <<Id(1), LET Subexpression(x) == x = 1 IN Subexpression(2), UNION {3}>>""")
  }

  test("operators of an instantiated module, including LOCAL operators") {
    assertImported(
        """---- MODULE M ----
          |CONSTANT N
          |K == N
          |LOCAL L(i) == i
          |A == <<K, L(2)>>
          |====""",
        """---- MODULE Root ----
          |K == 7
          |I == INSTANCE M WITH N <- K
          |B == <<I!A!1, I!A!2>>
          |====""",
    )("""K == 7
        |I == INSTANCE M WITH N <- K
        |B == <<LET Instance_M == INSTANCE M WITH N <- K IN Instance_M!K,
        |  LET Instance_M == INSTANCE M WITH N <- K IN Instance_M!L(2)>>""")
  }

  test("operators of a module without constants and variables") {
    // SANY does not tell us that these expressions come from an instance
    assertImported(
        """---- MODULE M ----
          |EXTENDS Sequences
          |K == 1
          |A == <<K, SelectSeq(<<2>>, LAMBDA x: x = 1), Len(<<2>>)>>
          |====""",
        """---- MODULE Root ----
          |K == 7
          |I == INSTANCE M
          |B == <<I!A!1, I!A!2, I!A!3>>
          |====""",
    )("""K == 7
        |I == INSTANCE M
        |B == <<LET Instance_M == INSTANCE M IN Instance_M!K,
        |  LET Instance_Sequences == INSTANCE Sequences IN
        |    Instance_Sequences!SelectSeq(<<2>>, LAMBDA x: x = 1),
        |  Len(<<2>>)>>""")
  }

  test("LOCAL operators of an extended module") {
    assertImported(
        """---- MODULE M ----
          |CONSTANT N
          |K == N
          |LOCAL L == N
          |A == <<K, L>>
          |====""",
        """---- MODULE Root ----
          |EXTENDS M
          |B == <<A!1, A!2>>
          |====""",
    )("""EXTENDS M
        |B == <<K, LET Instance_M == INSTANCE M IN Instance_M!L>>""")
  }

  test("nested instances") {
    assertImported(
        """---- MODULE M2 ----
          |CONSTANT N
          |K == N
          |A == <<N, K>>
          |====""",
        """---- MODULE M ----
          |CONSTANT P
          |D == P
          |J == INSTANCE M2 WITH N <- <<D, P>>
          |====""",
        """---- MODULE Root ----
          |I == INSTANCE M WITH P <- 1
          |B == I!J!A!1
          |C == I!J!A!2
          |====""",
    )("""I == INSTANCE M WITH P <- 1
        |B == LET Instance_M == INSTANCE M WITH P <- 1 IN <<Instance_M!D, 1>>
        |C ==
        |  LET Instance_M2 ==
        |    INSTANCE M2 WITH N <- LET Instance_M == INSTANCE M WITH P <- 1 IN <<Instance_M!D, 1>>
        |  IN Instance_M2!K""")
  }

  test("an instance with parameters inside an instantiated module") {
    assertImported(
        """---- MODULE M2 ----
          |CONSTANT Q
          |K(w) == <<Q, w>>
          |====""",
        """---- MODULE M ----
          |CONSTANT S
          |J(Q) == INSTANCE M2
          |A == <<J(S)!K(7), LET L(Q) == INSTANCE M2 IN L(S)!K(4)>>
          |====""",
        """---- MODULE Root ----
          |L == 2
          |I == INSTANCE M WITH S <- L
          |B == <<I!A!1, I!A!2>>
          |====""",
    )("""L == 2
        |I == INSTANCE M WITH S <- L
        |B == <<LET Instance_M == INSTANCE M WITH S <- L IN Instance_M!J(L)!K(7),
        |  LET L_1(Q) == INSTANCE M2 IN L_1(L)!K(4)>>""")
  }

  test("inner modules refer to the operators of the module around them") {
    assertImported("""---- MODULE Root ----
        |F == 1
        |---- MODULE M ----
        |CONSTANT N
        |A == <<F, N>>
        |====
        |---- MODULE M2 ----
        |I == INSTANCE M WITH N <- 2
        |B == <<I!A!1, I!A!2>>
        |====
        |====""")("""F == 1
        |CONSTANT N
        |A == <<F, N>>
        |I == INSTANCE M WITH N <- 2
        |B == <<F, 2>>""")
  }

  test("bound names do not capture the names in WITH") {
    assertImported(
        """---- MODULE M ----
          |CONSTANT S
          |A == <<\E x, x_1, y \in S: x = x_1, LET x(i) == <<i, S>> IN x(1)>>
          |B(x) == <<x, S>>
          |====""",
        """---- MODULE Root ----
          |VARIABLE x
          |I == INSTANCE M WITH S <- x
          |C == <<I!A!1, I!A!2>>
          |D == <<I!B(3)!1, I!B(3)!2>>
          |====""",
    )("""VARIABLE x
        |I == INSTANCE M WITH S <- x
        |C == <<\E x_1 \in x: \E x_1_1 \in x: \E y \in x: x_1 = x_1_1, LET x_1(i) == <<i, x>> IN x_1(1)>>
        |D == <<LET Subexpression(x_1) == x_1 IN Subexpression(3), LET Subexpression(x_1) == x IN Subexpression(3)>>""")
  }

  test("the parameters of an instance and the parameters of its operator") {
    assertImported(
        """---- MODULE M ----
          |CONSTANT S
          |B(x) == <<x, S>>
          |====""",
        """---- MODULE Root ----
          |P(x) == INSTANCE M WITH S <- {x}
          |C == <<P(3)!B(4)!1, P(3)!B(4)!2>>
          |Q(x) == INSTANCE M WITH S <- 1
          |D == Q(3)!B(4)!1
          |====""",
    )("""P(x) == INSTANCE M WITH S <- {x}
        |C == <<LET Subexpression(x, x_1) == x_1 IN Subexpression(3, 4),
        |  LET Subexpression(x, x_1) == {x} IN Subexpression(3, 4)>>
        |Q(x) == INSTANCE M WITH S <- 1
        |D == LET Subexpression(x, x_1) == x_1 IN Subexpression(3, 4)""")
  }

  test("the name of a subexpression as an operator argument") {
    assertImported(
        """---- MODULE M ----
          |CONSTANT S
          |B(x) == <<x, S>>
          |====""",
        """---- MODULE Root ----
          |VARIABLE x
          |I == INSTANCE M WITH S <- x
          |H(F(_)) == F(1)
          |C == H(I!B!2)
          |====""",
    )("""VARIABLE x
        |I == INSTANCE M WITH S <- x
        |H(F(_)) == F(1)
        |C == H(LAMBDA x_1: x)""")
  }

  /** Import the last module and compare its text with the expected one. */
  private def assertImported(modules: String*)(expected: String): Unit = {
    val sources = modules.map(text => Source.fromString(text.stripMargin))
    val importer = new SanyImporter(new SourceStore, createAnnotationStore())
    val (rootName, imported) = importer.loadFromSource(sources.last, sources.init)
    val buffer = new StringWriter
    val writer = new PrintWriter(buffer)
    new PrettyWriter(writer, TextLayout(), unflattened = true).write(imported(rootName), List())
    writer.flush()
    val text = buffer.toString.linesIterator.filterNot(l => l.startsWith("----") || l.startsWith("====")).mkString("\n")
    withClue(text) {
      assert(withoutSpaces(text) == withoutSpaces(expected.stripMargin))
    }
  }

  private def withoutSpaces(text: String): String = text.replaceAll("\\s+", "")
}
