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
