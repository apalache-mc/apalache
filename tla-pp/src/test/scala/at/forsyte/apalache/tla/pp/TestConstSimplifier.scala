package at.forsyte.apalache.tla.pp

import at.forsyte.apalache.tla.lir.TypedPredefs._
import at.forsyte.apalache.tla.lir.convenience._
import at.forsyte.apalache.tla.lir.convenience.tla._
import at.forsyte.apalache.tla.lir.transformations.impl.IdleTracker
import at.forsyte.apalache.tla.lir._
import at.forsyte.apalache.tla.lir.values.TlaInt
import org.junit.runner.RunWith
import org.scalacheck.Gen
import org.scalacheck.Prop.forAll
import org.scalatest.{AppendedClues, BeforeAndAfterEach}
import org.scalatest.funsuite.AnyFunSuite
import org.scalatest.matchers.should.Matchers
import org.scalatestplus.junit.JUnitRunner
import org.scalatestplus.scalacheck.Checkers

/**
 * Tests for ConstSimplifier.
 */
@RunWith(classOf[JUnitRunner])
class TestConstSimplifier extends AnyFunSuite with BeforeAndAfterEach with Checkers with AppendedClues with Matchers {
  private val intT = IntT1
  private val boolSetT = SetT1(BoolT1)
  private val intSetT = SetT1(IntT1)
  private val strSetT = SetT1(StrT1)

  private var simplifier: ConstSimplifier = _

  private val gens = new IrGenerators {
    override val maxArgs: Int = 3
  }
  private val ops =
    gens.simpleOperators ++ gens.logicOperators ++ gens.arithOperators ++ gens.setOperators ++ gens.functionOperators
  private val twoExpressions = for {
    e1 <- gens.genTlaEx(ops)(gens.emptyContext)
    e2 <- gens.genTlaEx(ops)(gens.emptyContext)
  } yield (e1, e2)

  private def nonemptySetGen(k: Int): Gen[TlaEx] = for {
    n <- Gen.choose(1, k)
    s <- Gen.pick(n, 0 until k).map(_.toSeq) // Converting generated Seq[Int] to an immutable Seq
    literalNonEmpty = tla.enumSet(s.map { i => tla.int(i).as(IntT1) }: _*).as(SetT1(IntT1))
    symbolic = tla.name("S").as(SetT1(IntT1))
    v <- Gen.oneOf(literalNonEmpty, symbolic)
  } yield v

  override def beforeEach(): Unit = {
    simplifier = new ConstSimplifier(new IdleTracker())
  }

  test("simplifies arithmetical operations with their neutral values") {
    val prop = forAll(gens.genTlaEx(ops)(gens.emptyContext)) { ex =>
      val expressions = List(
          tla.plus(tla.int(0), ex).as(IntT1),
          tla.plus(ex, tla.int(0)).as(IntT1),
          tla.minus(ex, tla.int(0)).as(IntT1),
          tla.mult(ex, tla.int(1)).as(IntT1),
          tla.mult(tla.int(1), ex).as(IntT1),
          tla.div(ex, tla.int(1)).as(IntT1),
          tla.exp(ex, tla.int(1)).as(IntT1),
          // A more complex case to ensure recursion works properly: ex + (x - x)
          tla.plus(ex, tla.minus(tla.name("x").as(IntT1), tla.name("x").as(IntT1)).as(IntT1)).as(IntT1),
      )
      expressions.forall({ expression =>
        try {
          val result = simplifier.simplify(expression)

          (result shouldBe simplifier.simplify(ex)).withClue(s"when simplifying ${expression.toString}")
          true
        } catch {
          case _: TlaInputError   => true
          case _: TypingException => true
        }
      })

    }
    check(prop, minSuccessful(1000), sizeRange(8))
  }

  test("simplifies arithmetical operations that result in 0") {
    val prop = forAll(gens.genTlaEx(ops)(gens.emptyContext)) { ex =>
      val expressions = List(
          tla.minus(ex, ex).as(IntT1),
          tla.mult(ex, tla.int(0)).as(IntT1),
          tla.mult(tla.int(0), ex).as(IntT1),
          tla.div(tla.int(0), ex).as(IntT1),
          tla.mod(ex, tla.int(1)).as(IntT1),
          tla.mod(ex, ex).as(IntT1),
      )

      // 0 ^ ex should not be 0 only when ex == 0
      try {
        if (simplifier.simplify(ex) != (tla.int(0).as(IntT1))) {
          expressions :+ (tla.exp(tla.int(0), ex).as(IntT1))
        }
      } catch {
        case _: TlaInputError   =>
        case _: TypingException =>
      }

      expressions.forall({ expression =>
        try {
          val result = simplifier.simplify(expression)

          (result shouldBe (tla.int(0).as(IntT1))).withClue(s"when simplifying ${expression.toString}")
          true
        } catch {
          case _: TlaInputError   => true
          case _: TypingException => true
        }
      })

    }
    check(prop, minSuccessful(1000), sizeRange(8))
  }

  test("simplifies arithmetical operations that result in 1") {
    val prop = forAll(gens.genTlaEx(ops)(gens.emptyContext)) { ex =>
      val expressions = List(
          tla.div(ex, ex).as(IntT1),
          tla.exp(tla.int(1), ex).as(IntT1),
      )
      expressions.forall({ expression =>
        try {
          val result = simplifier.simplify(expression)

          (result shouldBe (tla.int(1).as(IntT1))).withClue(s"when simplifying ${expression.toString}")
          true
        } catch {
          case _: TlaInputError   => true
          case _: TypingException => true
        }
      })

    }
    check(prop, minSuccessful(1000), sizeRange(8))
  }

  test("simplifies sums") {
    val prop = forAll { (a: BigInt, b: BigInt) =>
      val expression = tla.plus(tla.int(a), tla.int(b)).as(IntT1)
      val result = simplifier.simplify(expression)

      (result shouldBe (tla.int(a + b).as(IntT1))).withClue(s"when simplifying ${expression.toString}")
      true
    }
    check(prop, minSuccessful(1000), sizeRange(8))
  }

  test("simplifies subtractions") {
    val prop = forAll { (a: BigInt, b: BigInt) =>
      val expression = tla.minus(tla.int(a), tla.int(b)).as(IntT1)
      val result = simplifier.simplify(expression)

      (result shouldBe (tla.int(a - b).as(IntT1))).withClue(s"when simplifying ${expression.toString}")
      true
    }
    check(prop, minSuccessful(1000), sizeRange(8))
  }

  test("simplifies multiplications") {
    val prop = forAll { (a: BigInt, b: BigInt) =>
      val expression = tla.mult(tla.int(a), tla.int(b)).as(IntT1)
      val result = simplifier.simplify(expression)

      (result shouldBe (tla.int(a * b).as(IntT1))).withClue(s"when simplifying ${expression.toString}")
      true
    }
    check(prop, minSuccessful(1000), sizeRange(8))
  }

  test("simplifies divisions and mods according to the Euclidean definition") {
    val prop = forAll { (a: BigInt, b: BigInt) =>
      val division = tla.div(tla.int(a), tla.int(b)).as(IntT1)
      val modulus = tla.mod(tla.int(a), tla.int(b)).as(IntT1)

      if (b == 0) {
        intercept[TlaInputError] {
          simplifier.simplify(division)
        }.getMessage should startWith("Division by zero at")
        intercept[TlaInputError] {
          simplifier.simplify(modulus)
        }.getMessage should startWith("Mod by zero at")
      } else {
        // These properties uniquely determine q and r, without repeating the implementation.
        (simplifier.simplify(division), simplifier.simplify(modulus)) match {
          case (ValEx(TlaInt(q)), ValEx(TlaInt(r))) =>
            withClue(s"a = $a, b = $b, q = $q, r = $r: ") {
              a shouldBe b * q + r
              r should be >= BigInt(0)
              r should be < b.abs
            }

          case results => fail(s"Expected integer literals, found $results")
        }
      }
      true
    }
    check(prop, minSuccessful(1000), sizeRange(8))
  }

  test("simplifies signed divisions and mods, including arbitrary-precision operands") {
    val large = BigInt(1) << 100
    val cases = Seq[(BigInt, BigInt, BigInt, BigInt)](
        (100, 3, 33, 1),
        (-100, 3, -34, 2),
        (100, -3, -33, 1),
        (-100, -3, 34, 2),
        (1, 2, 0, 1),
        (-1, 2, -1, 1),
        (1, -2, 0, 1),
        (-1, -2, 1, 1),
        (0, 3, 0, 0),
        (0, -3, 0, 0),
        (6, 3, 2, 0),
        (-6, 3, -2, 0),
        (6, -3, -2, 0),
        (-6, -3, 2, 0),
        (100, 1, 100, 0),
        (-100, 1, -100, 0),
        (100, -1, -100, 0),
        (-100, -1, 100, 0),
        (-large - 1, large, -2, large - 1),
        (-large - 1, -large, 2, large - 1),
        (large + 1, -large, -1, 1),
        (BigInt(Long.MinValue), -1, -BigInt(Long.MinValue), 0),
        (-1, BigInt(Long.MinValue), 1, -BigInt(Long.MinValue) - 1),
    )
    cases.foreach { case (a, b, q, r) =>
      withClue(s"a = $a, b = $b: ") {
        simplifier.simplify(tla.div(tla.int(a), tla.int(b)).as(IntT1)) shouldBe tla.int(q).as(IntT1)
        simplifier.simplify(tla.mod(tla.int(a), tla.int(b)).as(IntT1)) shouldBe tla.int(r).as(IntT1)
      }
    }
  }

  test("simplifies unary minus before Euclidean division and modulus") {
    val negativeOne = tla.uminus(tla.int(1)).as(IntT1)
    val negativeTwo = tla.uminus(tla.int(2)).as(IntT1)
    simplifier.simplify(tla.div(negativeOne, tla.int(2)).as(IntT1)) shouldBe tla.int(-1).as(IntT1)
    simplifier.simplify(tla.div(negativeOne, negativeTwo).as(IntT1)) shouldBe tla.int(1).as(IntT1)
    simplifier.simplify(tla.mod(negativeOne, tla.int(2)).as(IntT1)) shouldBe tla.int(1).as(IntT1)
    simplifier.simplify(tla.mod(negativeOne, negativeTwo).as(IntT1)) shouldBe tla.int(1).as(IntT1)
  }

  test("rejects division and modulus by zero, including zero divided by zero") {
    Seq(-1, 0, 1).foreach { a =>
      intercept[TlaInputError] {
        simplifier.simplify(tla.div(tla.int(a), tla.int(0)).as(IntT1))
      }.getMessage should startWith("Division by zero at")
      intercept[TlaInputError] {
        simplifier.simplify(tla.mod(tla.int(a), tla.int(0)).as(IntT1))
      }.getMessage should startWith("Mod by zero at")
    }
  }

  // Since exponential operators are highly value dependent due to precision and sizes, let's use unit tests
  test("simplifies expoents when values are usual") {
    val base: BigInt = Int.MaxValue * 2
    val power: Int = 10
    val expression = tla.exp(tla.int(base), tla.int(power)).as(IntT1)
    val result = simplifier.simplify(expression)

    (result shouldBe (tla.int(base.pow(power)).as(IntT1))).withClue(s"when simplifying ${expression.toString}")
  }

  test("raises error when power is too big") {
    val base: BigInt = 8888888
    val power: BigInt = BigInt(Int.MaxValue) + 1000
    val expression = tla.exp(tla.int(base), tla.int(power)).as(IntT1)
    val thrown = intercept[TlaInputError] {
      simplifier.simplify(expression)
    }

    thrown.getMessage shouldBe ("The power at 8888888 ^ 2147484647 exceedes the limit of 2147483647")
  }

  test("raises error when result would be too big") {
    val base: Int = 2147483647
    val power: Int = 2103446789
    val expression = tla.exp(tla.int(base), tla.int(power)).as(IntT1)
    val thrown = intercept[TlaInputError] {
      simplifier.simplify(expression)
    }

    thrown.getMessage shouldBe ("The result of 2147483647 ^ 2103446789 exceedes the limit of 1.7976931348623157E308")
  }

  test("simplifies logical expressions that result in TRUE") {
    val prop = forAll(gens.genTlaEx(ops)(gens.emptyContext)) { ex =>
      val expressions = List(
          tla.eql(ex, ex).as(BoolT1),
          tla.or(ex, tla.bool(true).as(BoolT1)).as(BoolT1),
          tla.impl(ex, tla.bool(true).as(BoolT1)).as(BoolT1),
          tla.impl(tla.bool(false).as(BoolT1), ex).as(BoolT1),
      )
      expressions.forall({ expression =>
        try {
          val result = simplifier.simplify(expression)

          (result shouldBe (tla.bool(true).as(BoolT1))).withClue(s"when simplifying ${expression.toString}")
          true
        } catch {
          case _: TlaInputError   => true
          case _: TypingException => true
        }
      })

    }
    check(prop, minSuccessful(1000), sizeRange(8))
  }

  test("simplifies logical expressions that result in FALSE") {
    val prop = forAll(gens.genTlaEx(ops)(gens.emptyContext)) { ex =>
      val expressions = List(
          tla.neql(ex, ex).as(BoolT1),
          tla.and(ex, tla.bool(false).as(BoolT1)).as(BoolT1),
      )
      expressions.forall({ expression =>
        try {
          val result = simplifier.simplify(expression)

          (result shouldBe (tla.bool(false).as(BoolT1))).withClue(s"when simplifying ${expression.toString}")
          true
        } catch {
          case _: TlaInputError   => true
          case _: TypingException => true
        }
      })

    }
    check(prop, minSuccessful(1000), sizeRange(8))
  }

  test("simplifies logical expressions that result in part of the expression") {
    val prop = forAll(gens.genTlaEx(ops)(gens.emptyContext)) { ex =>
      val expressions = List(
          tla.and(ex).as(BoolT1),
          tla.and(ex, tla.bool(true).as(BoolT1)).as(BoolT1),
          tla.or(ex).as(BoolT1),
          tla.or(ex, tla.bool(false).as(BoolT1)).as(BoolT1),
          tla.ite(tla.bool(true).as(BoolT1), ex, tla.bool(false).as(BoolT1)).as(BoolT1),
          tla.ite(tla.bool(false).as(BoolT1), tla.bool(false).as(BoolT1), ex).as(BoolT1),
          tla.ite(ex, tla.bool(true).as(BoolT1), tla.bool(false).as(BoolT1)).as(BoolT1),
          tla.ite(ex, ex, ex).as(BoolT1),
          tla.not(tla.not(ex).as(BoolT1)).as(BoolT1),
      )
      expressions.forall({ expression =>
        try {
          val result = simplifier.simplify(expression)

          (result shouldBe simplifier.simplify(ex)).withClue(s"when simplifying ${expression.toString}")
          true
        } catch {
          case _: TlaInputError   => true
          case _: TypingException => true
        }
      })

    }
    check(prop, minSuccessful(1000), sizeRange(8))
  }

  test("simplifies logical expressions that result in part of the expression negated") {
    val prop = forAll(gens.genTlaEx(ops)(gens.emptyContext)) { ex =>
      val expressions = List(
          tla.impl(ex, tla.bool(false).as(BoolT1)).as(BoolT1),
          tla.ite(ex, tla.bool(false).as(BoolT1), tla.bool(true).as(BoolT1)).as(BoolT1),
      )

      expressions.forall({ expression =>
        try {
          val result = simplifier.simplify(expression)

          val negatedEx = tla.not(ex).as(BoolT1)
          (result shouldBe simplifier.simplify(negatedEx)).withClue(s"when simplifying ${expression.toString}")
          true
        } catch {
          case _: TlaInputError   => true
          case _: TypingException => true
        }
      })

    }
    check(prop, minSuccessful(1000), sizeRange(8))
  }

  test("evaluates relational expressions over constants") {
    val prop = forAll { (a: BigInt, b: BigInt) =>
      var trueExpressions: Seq[TlaEx] = Seq()
      var falseExpressions: Seq[TlaEx] = Seq()

      if (a < b) {
        trueExpressions = Seq(
            tla.lt(tla.int(a), tla.int(b)).as(BoolT1),
            tla.le(tla.int(a), tla.int(b)).as(BoolT1),
            tla.neql(tla.int(a), tla.int(b)).as(BoolT1),
        )

        falseExpressions = Seq(
            tla.eql(tla.int(a), tla.int(b)).as(BoolT1),
            tla.gt(tla.int(a), tla.int(b)).as(BoolT1),
            tla.ge(tla.int(a), tla.int(b)).as(BoolT1),
        )
      } else if (a > b) {
        trueExpressions = Seq(
            tla.gt(tla.int(a), tla.int(b)).as(BoolT1),
            tla.ge(tla.int(a), tla.int(b)).as(BoolT1),
            tla.neql(tla.int(a), tla.int(b)).as(BoolT1),
        )

        falseExpressions = Seq(
            tla.eql(tla.int(a), tla.int(b)).as(BoolT1),
            tla.lt(tla.int(a), tla.int(b)).as(BoolT1),
            tla.le(tla.int(a), tla.int(b)).as(BoolT1),
        )
      } else {
        trueExpressions = Seq(
            tla.ge(tla.int(a), tla.int(b)).as(BoolT1),
            tla.le(tla.int(a), tla.int(b)).as(BoolT1),
            tla.eql(tla.int(a), tla.int(b)).as(BoolT1),
        )

        falseExpressions = Seq(
            tla.neql(tla.int(a), tla.int(b)).as(BoolT1),
            tla.lt(tla.int(a), tla.int(b)).as(BoolT1),
            tla.gt(tla.int(a), tla.int(b)).as(BoolT1),
        )
      }

      trueExpressions.forall({ expression =>
        val result = simplifier.simplify(expression)

        (result shouldBe (tla.bool(true).as(BoolT1))).withClue(s"when simplifying ${expression.toString}")
        true
      })

      falseExpressions.forall({ expression =>
        val result = simplifier.simplify(expression)

        (result shouldBe (tla.bool(false).as(BoolT1))).withClue(s"when simplifying ${expression.toString}")
        true
      })
    }
    check(prop, minSuccessful(1000), sizeRange(8))
  }

  test("simplifies equality between strings") {
    val prop = forAll { (a: String, b: String) =>
      val eqlExpression = tla.eql(tla.str(a), tla.str(b)).as(BoolT1)
      val eqlResult = simplifier.simplify(eqlExpression)

      val neqlExpression = tla.neql(tla.str(a), tla.str(b)).as(BoolT1)
      val neqlResult = simplifier.simplify(neqlExpression)

      if (a == b) {
        (eqlResult shouldBe (tla.bool(true).as(BoolT1))).withClue(s"when simplifying ${eqlExpression.toString}")
        (neqlResult shouldBe (tla.bool(false).as(BoolT1))).withClue(s"when simplifying ${neqlExpression.toString}")
      } else {
        (eqlResult shouldBe (tla.bool(false).as(BoolT1))).withClue(s"when simplifying ${eqlExpression.toString}")
        (neqlResult shouldBe (tla.bool(true).as(BoolT1))).withClue(s"when simplifying ${neqlExpression.toString}")
      }
      true
    }
    check(prop, minSuccessful(1000), sizeRange(8))
  }

  test("simplifies quantifiers which rewrite to Boolean constants") {
    val prop = forAll(gens.genType1) { t: TlaType1 =>
      def n_x = tla.name("x").as(t)
      def n_S = tla.name("S").as(SetT1(t))
      def n_p = tla.name("p").as(BoolT1)

      def emptySet = tla.enumSet().as(SetT1(t))

      // \E x \in {}: P
      val existsEmpty = tla.exists(n_x, emptySet, n_p).as(BoolT1)
      val existsEmptyResult = simplifier.simplify(existsEmpty)
      // \A x \in {}: P
      val forallEmpty = tla.forall(n_x, emptySet, n_p).as(BoolT1)
      val forallEmptyResult = simplifier.simplify(forallEmpty)
      // \E x \in S: FALSE
      val existsFalse = tla.exists(n_x, n_S, tla.bool(false)).as(BoolT1)
      val existsFalseResult = simplifier.simplify(existsFalse)
      // \A x \in S: TRUE
      val forallTrue = tla.forall(n_x, n_S, tla.bool(true)).as(BoolT1)
      val forallTrueResult = simplifier.simplify(forallTrue)

      (existsEmptyResult shouldBe (tla.bool(false).as(BoolT1))).withClue(s"when simplifying ${existsEmpty.toString}")
      (forallEmptyResult shouldBe (tla.bool(true).as(BoolT1))).withClue(s"when simplifying ${forallEmpty.toString}")
      (existsFalseResult shouldBe (tla.bool(false).as(BoolT1))).withClue(s"when simplifying ${existsFalse.toString}")
      (forallTrueResult shouldBe (tla.bool(true).as(BoolT1))).withClue(s"when simplifying ${forallTrue.toString}")
      true
    }
    check(prop, minSuccessful(1000), sizeRange(8))
  }

  test("""{"a", "b", "c"} \\union {"e", "d"} becomes {"a", "b", "c", "d", "e"}""") {
    val set1 = enumSet(str("a"), str("b"), str("c")).as(strSetT)
    val set2 = enumSet(str("e"), str("d")).as(strSetT)
    val unionSet = cup(set1, set2).as(strSetT)
    val output = simplifier.apply(unionSet)
    val expected = enumSet(str("a"), str("b"), str("c"), str("d"), str("e")).as(strSetT)
    assert(output == expected)
  }

  test("""{2, 4, 2, 5} \\union {3, 6} becomes {2, 3, 4, 5, 6}""") {
    val set1 = enumSet(int(2), int(4), int(2), int(5)).as(intSetT)
    val set2 = enumSet(int(3), int(6)).as(intSetT)
    val unionSet = cup(set1, set2).as(intSetT)
    val output = simplifier.apply(unionSet)
    val expected = enumSet(int(2), int(3), int(4), int(5), int(6)).as(intSetT)
    assert(output == expected)
  }

  test("""{TRUE} \\union {FALSE} becomes {FALSE, TRUE}""") {
    val set1 = enumSet(bool(true)).as(boolSetT)
    val set2 = enumSet(bool(false)).as(boolSetT)
    val unionSet = cup(set1, set2).as(boolSetT)
    val output = simplifier.apply(unionSet)
    val expected = enumSet(bool(false), bool(true)).as(boolSetT)
    assert(output == expected)
  }

  test("""{"a", "b", "c"} \\ {"b"} becomes {"a", "c"}""") {
    val set1 = enumSet(str("a"), str("b"), str("c")).as(strSetT)
    val set2 = enumSet(str("b")).as(strSetT)
    val unionSet = setminus(set1, set2).as(strSetT)
    val output = simplifier.apply(unionSet)
    val expected = enumSet(str("a"), str("c")).as(strSetT)
    assert(output == expected)
  }

  test("""{2, 4, 2, 5} \\ {2} becomes {4, 5}""") {
    val set1 = enumSet(int(2), int(4), int(2), int(5)).as(intSetT)
    val set2 = enumSet(int(2)).as(intSetT)
    val diffSet = setminus(set1, set2).as(intSetT)
    val output = simplifier.apply(diffSet)
    val expected = enumSet(int(4), int(5)).as(intSetT)
    assert(output == expected)
  }

  test("""{TRUE, FALSE} \\ {TRUE} becomes {FALSE}""") {
    val set1 = enumSet(bool(true), bool(false)).as(boolSetT)
    val set2 = enumSet(bool(true)).as(boolSetT)
    val diffSet = setminus(set1, set2).as(boolSetT)
    val output = simplifier.apply(diffSet)
    val expected = enumSet(bool(false)).as(boolSetT)
    assert(output == expected)
  }

  test("""{"a", "b", "c"} \\cap {"a", "d"} becomes {"a"}""") {
    val set1 = enumSet(str("a"), str("b"), str("c")).as(strSetT)
    val set2 = enumSet(str("a"), str("d")).as(strSetT)
    val unionSet = cap(set1, set2).as(strSetT)
    val output = simplifier.apply(unionSet)
    val expected = enumSet(str("a")).as(strSetT)
    assert(output == expected)
  }

  test("""{2, 4, 2, 5} \\cap {5, 2} becomes {2, 5}""") {
    val set1 = enumSet(int(2), int(4), int(2), int(5)).as(intSetT)
    val set2 = enumSet(int(5), int(2)).as(intSetT)
    val intersection = cap(set1, set2).as(intSetT)
    val output = simplifier.apply(intersection)
    val expected = enumSet(int(2), int(5)).as(intSetT)
    assert(output == expected)
  }

  test("""{TRUE} \\cap {FALSE} becomes {}""") {
    val set1 = enumSet(bool(true)).as(boolSetT)
    val set2 = enumSet(bool(false)).as(boolSetT)
    val intersection = cap(set1, set2).as(boolSetT)
    val output = simplifier.apply(intersection)
    val expected = enumSet().as(boolSetT)
    assert(output == expected)
  }

  // #1238: set simplifications that hold for an arbitrary set S, not only set enumerations

  test("""x \in {} becomes FALSE""") {
    val input = in(name("x").as(IntT1), enumSet().as(intSetT)).as(BoolT1)
    assert(simplifier.apply(input) == bool(false).as(BoolT1))
  }

  test("""{} \subseteq S and S \subseteq S become TRUE""") {
    val s = name("S").as(intSetT)
    assert(simplifier.apply(subseteq(enumSet().as(intSetT), s).as(BoolT1)) == bool(true).as(BoolT1))
    assert(simplifier.apply(subseteq(s, s).as(BoolT1)) == bool(true).as(BoolT1))
  }

  test("""union with the empty set and S \cup S simplify""") {
    val s = name("S").as(intSetT)
    assert(simplifier.apply(cup(enumSet().as(intSetT), s).as(intSetT)) == s)
    assert(simplifier.apply(cup(s, enumSet().as(intSetT)).as(intSetT)) == s)
    assert(simplifier.apply(cup(s, s).as(intSetT)) == s)
  }

  test("""intersection with the empty set and S \cap S simplify""") {
    val s = name("S").as(intSetT)
    assert(simplifier.apply(cap(enumSet().as(intSetT), s).as(intSetT)) == enumSet().as(intSetT))
    assert(simplifier.apply(cap(s, enumSet().as(intSetT)).as(intSetT)) == enumSet().as(intSetT))
    assert(simplifier.apply(cap(s, s).as(intSetT)) == s)
  }

  test("""setminus with the empty set and S \ S simplify""") {
    val s = name("S").as(intSetT)
    assert(simplifier.apply(setminus(enumSet().as(intSetT), s).as(intSetT)) == enumSet().as(intSetT))
    assert(simplifier.apply(setminus(s, enumSet().as(intSetT)).as(intSetT)) == s)
    assert(simplifier.apply(setminus(s, s).as(intSetT)) == enumSet().as(intSetT))
  }

  test("""Cardinality({"a", "b", "c"}) becomes 3""") {
    val input = card(enumSet(str("a"), str("b"), str("c")).as(strSetT)).as(intT)
    val output = simplifier.apply(input)
    val expected = int(3).as(intT)
    assert(expected == output)
  }

  test("""Cardinality({"a", "b", "c", "b", "c", "a"}) becomes 3""") {
    val input = card(enumSet(str("a"), str("b"), str("c")).as(strSetT)).as(intT)
    val output = simplifier.apply(input)
    val expected = int(3).as(intT)
    assert(expected == output)
  }

  test("""Cardinality({1, 2, 3}) becomes 3""") {
    val input = card(enumSet(int(1), int(2), int(3)).as(intSetT)).as(intT)
    val output = simplifier.apply(input)
    val expected = int(3).as(intT)
    assert(expected == output)
  }

  test("""Cardinality({1, 2, 3, 2, 3, 1}) becomes 3""") {
    val input = card(enumSet(int(1), int(2), int(3), int(2), int(3), int(1)).as(intSetT)).as(intT)
    val output = simplifier.apply(input)
    val expected = int(3).as(intT)
    assert(expected == output)
  }

  test("""Cardinality({1, 2, 3, 4 - 1}) becomes 3""") {
    val input = card(enumSet(int(1), int(2), minus(int(4), int(1)).as(intT)).as(intSetT)).as(intT)
    val output = simplifier.apply(input)
    val expected = int(3).as(intT)
    assert(expected == output)
  }

  test("simplifies quantifiers which rewrite to set emptiness checks") {
    val prop = forAll(nonemptySetGen(10)) { setEx =>
      def n_x = tla.name("x").as(IntT1)

      def emptySet = tla.enumSet().as(SetT1(IntT1))

      // \E x \in S: TRUE
      val existsTrue = tla.exists(n_x, setEx, tla.bool(true)).as(BoolT1)
      val existsTrueResult = simplifier.simplify(existsTrue)
      // \A x \in S: FALSE
      val forallFalse = tla.forall(n_x, setEx, tla.bool(false)).as(BoolT1)
      val forallFalseResult = simplifier.simplify(forallFalse)

      def eql = tla.eql(setEx, emptySet).as(BoolT1)

      (existsTrueResult shouldBe (tla.not(eql).as(BoolT1))).withClue(s"when simplifying ${existsTrue.toString}")
      (forallFalseResult shouldBe eql).withClue(s"when simplifying ${forallFalse.toString}")

      true
    }
    check(prop, minSuccessful(1000), sizeRange(8))
  }

  test("evaluates logical expressions over constants") {
    val trueExpressions: Seq[TlaEx] = Seq(
        tla.not(tla.bool(false)).as(BoolT1),
        tla.impl(tla.bool(false), tla.bool(true)).as(BoolT1),
        tla.impl(tla.bool(false), tla.bool(false)).as(BoolT1),
        tla.impl(tla.bool(true), tla.bool(true)).as(BoolT1),
        tla.and(tla.bool(true)).as(BoolT1),
        tla.and().as(BoolT1),
    )

    val falseExpressions: Seq[TlaEx] = Seq(
        tla.not(tla.bool(true)).as(BoolT1),
        tla.impl(tla.bool(true), tla.bool(false)).as(BoolT1),
        tla.or(tla.bool(false)).as(BoolT1),
        tla.or().as(BoolT1),
    )

    trueExpressions.forall({ expression =>
      val result = simplifier.simplify(expression)

      (result shouldBe (tla.bool(true).as(BoolT1))).withClue(s"when simplifying ${expression.toString}")
      true
    })

    falseExpressions.forall({ expression =>
      val result = simplifier.simplify(expression)

      (result shouldBe (tla.bool(false).as(BoolT1))).withClue(s"when simplifying ${expression.toString}")
      true
    })
  }

  test("simplifies operations over multiple expressions") {
    val prop = forAll(twoExpressions) { expressions =>
      expressions match {
        case (e1, e2) =>
          val expectations = Map(
              // x /= y = !(x = y)
              (tla.neql(e1, e2).as(BoolT1)) -> (tla.not(tla.eql(e1, e2).as(BoolT1)).as(BoolT1)),
              // !(x /= y) = x = y
              (tla.not(tla.neql(e1, e2).as(BoolT1)).as(BoolT1)) -> (tla.eql(e1, e2).as(BoolT1)),
              // TRUE /\ x /\ y = x /\ y
              (tla.and(tla.bool(true).as(BoolT1), e1, e2).as(BoolT1)) -> (tla.and(e1, e2).as(BoolT1)),
              // FALSE \/ x \/ y = x \/ y
              (tla.or(tla.bool(false).as(BoolT1), e1, e2).as(BoolT1)) -> (tla.or(e1, e2).as(BoolT1)),
              // IF x THEN FALSE ELSE y = !x /\ y
              (tla
                .ite(e1, tla.bool(false).as(BoolT1), e2)
                .as(BoolT1)) -> (tla.and(tla.not(e1).as(BoolT1), e2).as(BoolT1)),
              // IF x THEN TRUE ELSE y = x \/ y
              (tla.ite(e1, tla.bool(true).as(BoolT1), e2).as(BoolT1)) -> (tla.or(e1, e2).as(BoolT1)),
              // x \notin y = !(x \in y)
              (tla.notin(e1, e2).as(BoolT1)) -> (tla.not(tla.in(e1, e2).as(BoolT1)).as(BoolT1)),
              // !(x \notin y) = x \in y
              (tla.not(tla.notin(e1, e2).as(BoolT1)).as(BoolT1)) -> (tla.in(e1, e2).as(BoolT1)),
          )

          expectations.forall { case (expression, expectedSimplification) =>
            try {
              val result = simplifier.simplify(expression)
              (result shouldBe simplifier.simplify(expectedSimplification)).withClue(
                  s"when simplifying ${expression.toString}")

              true
            } catch {
              case _: TlaInputError   => true
              case _: TypingException => true
            }
          }
      }
    }
    check(prop, minSuccessful(1000), sizeRange(8))
  }

}
