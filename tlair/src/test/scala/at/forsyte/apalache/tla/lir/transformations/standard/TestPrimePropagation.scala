package at.forsyte.apalache.tla.lir.transformations.standard

import at.forsyte.apalache.tla.lir.convenience.tla
import at.forsyte.apalache.tla.lir.oper.TlaActionOper
import at.forsyte.apalache.tla.lir.transformations.impl.IdleTracker
import at.forsyte.apalache.tla.lir.{IrGenerators, LetInEx, NameEx, OperEx, TlaEx, TlaOperDecl}
import org.scalacheck.Prop
import org.scalacheck.Prop.{falsified, forAll, passed}
import org.scalatestplus.scalacheck.Checkers
import at.forsyte.apalache.tla.lir.UntypedPredefs._
import org.junit.runner.RunWith
import org.scalatestplus.junit.JUnitRunner
import org.scalatest.BeforeAndAfter
import org.scalatest.funsuite.AnyFunSuite

/**
 * Tests of PrimePropagation.
 */
@RunWith(classOf[JUnitRunner])
class TestPrimePropagation extends AnyFunSuite with BeforeAndAfter with Checkers {

  import tla._

  private var transformer: PrimePropagation = _

  before {
    transformer = new PrimePropagation(new IdleTracker, Set("x", "y"))
  }

  test("a name should not be primed") {
    val input = name("x").untyped()
    val output = transformer(input)
    assert(output == input)
  }

  test("a constant should not be primed") {
    val input = name("N").untyped()
    val output = transformer(input)
    assert(output == input)
  }

  test("a primed variable stays primed") {
    val input = prime(name("x")).untyped()
    val output = transformer(input)
    assert(output == input)
  }

  test("a primed literal is de-primed") {
    val intEx = int(2021).untyped()
    val input = prime(intEx)
    val output = transformer(input)
    assert(intEx == output)
  }

  test("a primed constant is de-primed") {
    val const = name("N").untyped()
    val input = prime(const)
    val output = transformer(input)
    assert(const == output)
  }

  test("prime is propagated in operator") {
    val input = prime(appFun(name("x"), name("y")))
    val output = transformer(input)
    val expected = appFun(prime(name("x")), prime(name("y"))).untyped()
    assert(expected == output)
  }

  test("prime is propagated in LET-IN") {
    val fooDecl = TlaOperDecl("Foo", List.empty, appFun(name("x"), name("y")))
    val letIn = LetInEx(appOp(name("Foo")), fooDecl)
    val input = prime(letIn)
    val output = transformer(input)
    val expectedDecl = TlaOperDecl("Foo", List.empty, appFun(prime(name("x")), prime(name("y"))))
    val expectedLetIn = LetInEx(appOp(name("Foo")), expectedDecl)
    assert(expectedLetIn == output)
  }

  test("a primed operator of LET-IN gets a primed copy") {
    // LET A == x  B == A  C == B IN B' = A
    val a = TlaOperDecl("A", List.empty, name("x"))
    val b = TlaOperDecl("B", List.empty, appOp(name("A")))
    val c = TlaOperDecl("C", List.empty, appOp(name("B")))
    val input = LetInEx(eql(prime(appOp(name("B"))), appOp(name("A"))), a, b, c)
    val output = transformer(input)
    // C' is not used, so C has no primed copy
    val primedA = TlaOperDecl("__primed_A", List.empty, prime(name("x")))
    val primedB = TlaOperDecl("__primed_B", List.empty, appOp(name("__primed_A")))
    val expected = LetInEx(eql(appOp(name("__primed_B")), appOp(name("A"))), a, primedA, b, primedB, c)
    assert(expected == output)
  }

  test("a primed operator is defined around a nested LET-IN") {
    // LET A == x IN LET B == A' IN B
    val a = TlaOperDecl("A", List.empty, name("x"))
    val b = TlaOperDecl("B", List.empty, prime(appOp(name("A"))))
    val output = transformer(LetInEx(LetInEx(appOp(name("B")), b), a))
    val primedA = TlaOperDecl("__primed_A", List.empty, prime(name("x")))
    val newB = TlaOperDecl("B", List.empty, appOp(name("__primed_A")))
    val expected = LetInEx(LetInEx(appOp(name("B")), newB), a, primedA)
    assert(expected == output)
  }

  private def onlyNamesArePrimed: TlaEx => Prop = {
    case OperEx(TlaActionOper.prime, NameEx(_)) =>
      passed

    case OperEx(TlaActionOper.prime, _*) =>
      falsified

    case OperEx(_, args @ _*) =>
      args.map(onlyNamesArePrimed).foldLeft(passed)(_ && _)

    case LetInEx(body, defs @ _*) =>
      defs.map(d => onlyNamesArePrimed(d.body)).foldLeft(onlyNamesArePrimed(body))(_ && _)

    case _ => passed
  }

  test("prime applies only to names after the transformation") {
    val gens = new IrGenerators {
      override val maxArgs: Int = 10
    }

    val prop = {
      forAll(gens.genTlaEx(gens.simpleOperators ++ gens.arithOperators :+ TlaActionOper.prime)(gens.emptyContext)) {
        ex =>
          onlyNamesArePrimed(transformer(ex))
      }
    }

    check(prop, minSuccessful(1000), sizeRange(10))
  }
}
