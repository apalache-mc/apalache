package at.forsyte.apalache.io.lir

import at.forsyte.apalache.tla.lir.UntypedPredefs._
import at.forsyte.apalache.tla.lir._
import at.forsyte.apalache.tla.lir.convenience.tla._
import at.forsyte.apalache.tla.lir.oper.{TlaModuleOper, TlaOper, TlaTheoremOper}
import org.junit.runner.RunWith
import org.scalatest.funsuite.AnyFunSuite
import org.scalatestplus.junit.JUnitRunner

import java.io.{PrintWriter, StringWriter}

/** Tests for the syntax that is present only in unflattened modules. */
@RunWith(classOf[JUnitRunner])
class TestPrettyWriterUnflattened extends AnyFunSuite {
  private def print(write: PrettyWriter => Unit, unflattened: Boolean = true): String = {
    val buffer = new StringWriter()
    val output = new PrintWriter(buffer)
    write(new PrettyWriter(output, TextLayout().copy(textWidth = 40), unflattened = unflattened))
    output.flush()
    buffer.toString.trim
  }

  private def printEx(ex: TlaEx): String = print(_.write(ex))

  private def printDecl(decl: TlaDecl): String = print(_.write(decl))

  private def apply(name: String, args: TlaEx*): TlaEx = OperEx(TlaOper.apply, NameEx(name) +: args: _*)

  private val instance = TlaInstanceDecl(Some("I"), List(OperParam("p")), "M", Seq("x" -> name("x"), "y" -> int(1)))

  test("the names are printed as they are") {
    assert("2PC!Init" == printEx(apply("2PC!Init")))
    assert("id2PC_i_Init" == print(_.write(apply("2PC!Init")), unflattened = false))
  }

  test("instances") {
    assert("I(p) == INSTANCE M WITH y <- 1" == printDecl(instance))
    val local = TlaInstanceDecl(None, List(), "M", Seq("x" -> name("x")), isLocal = true)
    assert("LOCAL INSTANCE M" == printDecl(local))
  }

  test("an instance in LET-IN") {
    val select = OperEx(TlaModuleOper.select, name("I"), int(2), name("Op"))
    val let = LetInEx(OperEx(TlaOper.apply, select, int(3)), LetInstance(instance))
    assert("LET I(p) == INSTANCE M WITH y <- 1 IN\nI(2)!Op(3)" == printEx(let))
  }

  test("a nested instance") {
    val outer = OperEx(TlaModuleOper.select, name("I"), int(1), name("J"))
    assert("I(1)!J(2)!Op" == printEx(OperEx(TlaModuleOper.select, outer, int(2), name("Op"))))
  }

  test("a module with EXTENDS and an inner module") {
    val inner = TlaModule("Inner", Seq(TlaVarDecl("y")))
    val module = TlaModule("Outer", Seq(TlaInnerModuleDecl(inner)), Seq("Integers", "Sequences"))
    val expected =
      """------------- MODULE Outer -------------
        |
        |EXTENDS Integers, Sequences
        |
        |------------- MODULE Inner -------------
        |
        |VARIABLE y
        |
        |========================================
        |
        |
        |========================================""".stripMargin
    assert(expected == print(_.write(module)))
  }

  test("a local operator") {
    val decl = TlaOperDecl("A", List(OperParam("x")), name("x"))
    decl.isLocal = true
    assert("LOCAL A(x) == x" == printDecl(decl))
  }

  test("constant operators") {
    val decl = TlaConstDecl("Op")
    decl.arity = 2
    assert("CONSTANT Op(_, _)" == printDecl(decl))
  }

  test("theorems") {
    val newX = OperEx(TlaTheoremOper.declare, str("CONSTANT"), name("x"), int(0), name("S"))
    val newP = OperEx(TlaTheoremOper.declare, str("STATE"), name("P"), int(1))
    val sequent = OperEx(TlaTheoremOper.assumeProve, newX, newP, apply("P", name("x")))
    assert("THEOREM T == TRUE" == printDecl(TlaTheoremDecl(Some("T"), bool(true))))
    val expected =
      """THEOREM
        |  ASSUME
        |    NEW x \in S,
        |    NEW STATE P(_)
        |  PROVE
        |    P(x)""".stripMargin
    assert(expected == printDecl(TlaTheoremDecl(None, sequent)))
  }

  test("@ in EXCEPT") {
    val ex = except(name("r"), tuple(str("f")), plus(name("@"), int(1)))
    assert("[ r EXCEPT !.f = @ + 1 ]" == printEx(ex))
  }
}
