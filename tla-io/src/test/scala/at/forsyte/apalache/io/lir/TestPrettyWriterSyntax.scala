package at.forsyte.apalache.io.lir

import at.forsyte.apalache.tla.lir.UntypedPredefs._
import at.forsyte.apalache.tla.lir._
import at.forsyte.apalache.tla.lir.convenience.tla._
import at.forsyte.apalache.tla.lir.oper.{TlaFunOper, TlaOper}
import at.forsyte.apalache.tla.lir.values.{TlaDecimal, TlaRealInfinity}
import org.junit.runner.RunWith
import org.scalatest.funsuite.AnyFunSuite
import org.scalatestplus.junit.JUnitRunner

import java.io.{PrintWriter, StringWriter}

/** Tests for the spelling of operators, names, and literals. */
@RunWith(classOf[JUnitRunner])
class TestPrettyWriterSyntax extends AnyFunSuite {
  private def print(write: PrettyWriter => Unit): String = {
    val buffer = new StringWriter()
    val output = new PrintWriter(buffer)
    write(new PrettyWriter(output, TextLayout().copy(textWidth = 40)))
    output.flush()
    buffer.toString.trim
  }

  private def printEx(ex: TlaEx): String = print(_.write(ex))

  private def printDecl(decl: TlaDecl): String = print(_.write(decl))

  private def apply(name: String, args: TlaEx*): TlaEx = OperEx(TlaOper.apply, NameEx(name) +: args: _*)

  test("fields of records") {
    assert("r.f" == printEx(appFun(name("r"), str("f"))))
    // these fields are not identifiers
    Seq("a b", "1", "IF", "WF_x").foreach { field =>
      assert(s"""r["$field"]""" == printEx(appFun(name("r"), str(field))))
    }
  }

  test("user-defined infix operators") {
    val (a, b, c) = (name("a"), name("b"), name("c"))
    assert("a ++ b ++ c" == printEx(apply("++", apply("++", a, b), c)))
    assert("a ++ (b ++ c)" == printEx(apply("++", a, apply("++", b, c))))
    assert("(a ++ b) \\oplus c" == printEx(apply("\\oplus", apply("++", a, b), c)))
    val body = plus(name("x"), name("y"))
    assert("x ++ y == x + y" == printDecl(TlaOperDecl("++", List(OperParam("x"), OperParam("y")), body)))
  }

  test("user-defined prefix and postfix operators") {
    assert("(-x)^+" == printEx(apply("^+", apply("-.", name("x")))))
    assert("-. x == x" == printDecl(TlaOperDecl("-.", List(OperParam("x")), name("x"))))
    assert("x ^+ == x" == printDecl(TlaOperDecl("^+", List(OperParam("x")), name("x"))))
  }

  test("left-associative operators") {
    val (a, b, c) = (name("a"), name("b"), name("c"))
    assert("a - b - c" == printEx(minus(minus(a, b), c)))
    assert("a - (b - c)" == printEx(minus(a, minus(b, c))))
    assert("a /\\ b /\\ c" == printEx(and(and(a, b), c)))
    // both operators are left-associative, but they cannot be mixed
    assert("(a \\/ b) /\\ c" == printEx(and(or(a, b), c)))
  }

  test("a list inside a chain of conjunctions is parenthesized") {
    val list = or(name("a"), name("b"), name("c"))
    val expected =
      """x /\ (
        |  \/ a
        |  \/ b
        |  \/ c) /\ y""".stripMargin.replaceAll("\\s+", " ")
    assert(expected == printEx(and(and(name("x"), list), name("y"))).replaceAll("\\s+", " "))
  }

  test("literals") {
    assert(""""a\\b \"c\" \n"""" == printEx(str("a\\b \"c\" \n")))
    assert("1.50" == printEx(ValEx(TlaDecimal(BigDecimal("1.50")))))
    assert("Infinity" == printEx(ValEx(TlaRealInfinity)))
  }

  test("mutually recursive operators") {
    val isEven = TlaOperDecl("Even", List(OperParam("n")), apply("Odd", name("n")))
    val isOdd = TlaOperDecl("Odd", List(OperParam("n")), apply("Even", name("n")))
    isEven.isRecursive = true
    isOdd.isRecursive = true
    val expected =
      """LET
        |  RECURSIVE Even(_)
        |  RECURSIVE Odd(_)
        |  Even(n) == Odd(n)
        |  Odd(n) == Even(n)
        |IN
        |Odd(3)""".stripMargin
    assert(expected == printEx(letIn(apply("Odd", int(3)), isEven, isOdd)))
  }

  test("a recursive function of an instance") {
    val body = appFun(OperEx(TlaFunOper.recFunRef), name("x"))
    val decl = TlaOperDecl("I!f", List(), OperEx(TlaFunOper.recFunDef, body, name("x"), name("S")))
    assert("I_i_f[x \\in S] == I_i_f[x]" == printDecl(decl))
  }

  test("reserved words are not valid names") {
    assert("VARIABLE STATE_" == printDecl(TlaVarDecl("STATE")))
    // the application of a LAMBDA expression, which has no syntax in TLA+
    val lambda = TlaOperDecl("LAMBDA", List(OperParam("x")), name("x"))
    assert("LET LAMBDA_(x) == x IN LAMBDA_(1)" == printEx(letIn(apply("LAMBDA", int(1)), lambda)))
  }
}
