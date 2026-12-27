package at.forsyte.apalache.io.json

import at.forsyte.apalache.io.json.ujsonimpl.{TlaToUJson, UJsonToTla}
import at.forsyte.apalache.io.lir.{TlaType1PrinterPredefs, TypeTagReader}
import at.forsyte.apalache.tla.lir.UntypedPredefs._
import at.forsyte.apalache.tla.lir._
import at.forsyte.apalache.tla.lir.convenience.tla
import at.forsyte.apalache.tla.lir.oper.{TlaModuleOper, TlaTheoremOper}
import at.forsyte.apalache.tla.lir.values.{TlaBoolSet, TlaIntSet, TlaNatSet, TlaRealInfinity, TlaRealSet, TlaStrSet}
import org.junit.runner.RunWith
import org.scalacheck.Prop.{forAll, AnyOperators}
import org.scalatest.funsuite.AnyFunSuite
import org.scalatestplus.junit.JUnitRunner
import org.scalatestplus.scalacheck.Checkers

@RunWith(classOf[JUnitRunner])
class TestUJsonToTla extends AnyFunSuite with Checkers {
  import TlaType1PrinterPredefs._
  implicit val reader: TypeTagReader = DefaultTagJsonReader

  val dec = new UJsonToTla(sourceStoreOpt = None)
  val enc = new TlaToUJson(locatorOpt = None)

  test("dec(enc(x)) =?= x") {
    val exs: Seq[TlaEx] = Seq(
        tla.and(tla.name("x"), tla.bool(true)),
        tla.ite(tla.name("p"), tla.name("A"), tla.name("B")),
        tla.letIn(
            tla.appOp(tla.name("A"), tla.int(1)),
            tla
              .declOp(
                  "A",
                  tla.plus(tla.name("p"), tla.int(1)),
                  OperParam("p"),
              )
              .withTag(Untyped)
              .asInstanceOf[TlaOperDecl],
        ),
    )

    exs.foreach { ex =>
      val encEx = enc(ex)
      val decEx = dec.asTlaEx(encEx)
      assert(decEx == ex)
    }

    val decls: Seq[TlaDecl] = Seq(
        tla.declOp("X", tla.eql(tla.name("a"), tla.int(1)), OperParam("a")),
        TlaAssumeDecl(None, tla.eql(tla.int(1), tla.int(0))),
        TlaConstDecl("c"),
        TlaVarDecl("v"),
    )

    decls.foreach { decl =>
      assert(dec.asTlaDecl(enc(decl)) == decl)
    }

    val modules: Seq[TlaModule] = Seq(
        new TlaModule("Empty", Seq.empty),
        new TlaModule("Module", decls),
    )

    modules.foreach { m =>
      assert(dec.asTlaModule(enc(m)) == m)
    }

    assert(dec.fromRoot(enc.makeRoot(modules)) == modules)
  }

  test("Unflattened modules") {
    val x = NameEx("x")
    val constant = TlaConstDecl("Op")
    constant.arity = 2
    val local = TlaOperDecl("L", Nil, OperEx(TlaModuleOper.select, NameEx("I"), x, NameEx("Q")))
    local.isLocal = true
    val instance = TlaInstanceDecl(Some("I"), List(OperParam("p", 1)), "M", Seq("c" -> x), isLocal = true)
    val letIn = TlaOperDecl("U", Nil, LetInEx(NameEx("I!R"), LetInstance(instance.copy(isLocal = false))))
    val newSymbol = OperEx(TlaTheoremOper.declare, tla.str("CONSTANT"), x, tla.int(0), tla.intSet())
    val theorem = TlaTheoremDecl(Some("T"), OperEx(TlaTheoremOper.assumeProve, newSymbol, x))
    val inner = TlaModule("Inner", Seq(TlaTheoremDecl(None, tla.bool(true))))
    val unnamed = TlaInstanceDecl(None, Nil, "Inner", Nil)
    val decls = Seq(constant, local, instance, letIn, theorem, TlaInnerModuleDecl(inner), unnamed)
    val module = TlaModule("Outer", decls, extendsModules = Seq("Naturals", "Sequences"))

    val json = enc(module)
    val decoded = dec.asTlaModule(json)
    assert(decoded == module)
    // equality ignores the flags such as isLocal, so compare the JSON too
    assert(enc(decoded) == json)
  }

  test("JSON of a flat module does not have the fields of unflattened modules") {
    val json = enc(TlaModule("M", Seq(TlaConstDecl("N"), TlaOperDecl("A", Nil, tla.int(1))))).value
    assert(!json.obj.contains("extends"))
    assert(!json("declarations")(0).obj.contains("arity"))
    assert(!json("declarations")(1).obj.contains("isLocal"))
  }

  test("Predef sets (see #1281)") {
    val sets: Seq[ValEx] = Seq(
        TlaIntSet,
        TlaNatSet,
        TlaBoolSet,
        TlaStrSet,
        TlaRealSet,
        TlaRealInfinity,
    ).map { v =>
      ValEx(v).withTag(Untyped)
    }

    sets.foreach { s =>
      assert(dec.asTlaEx(enc(s)) == s)
    }

  }

  test("TypeReader correctly reads valid type strings and fails on invalid type strings") {
    val valid: Seq[String] = Seq(
        "Untyped",
        "Int",
        "Set(Bool)",
        "() => a -> b",
        "(UT, Int) => [x: Str]",
    )

    val invalid: Seq[String] = Seq(
        "",
        "SomeType",
        "Untyped()",
        "-12",
        "Set(true)",
        "() > a -> b",
        "(UT, Int) => [x: 9]",
        "Typed[Str](\"cake\")",
    )

    // No throw
    valid.foreach { s =>
      DefaultTagJsonReader.apply(s)
    }
    invalid.foreach { s =>
      assertThrows[JsonDeserializationError] {
        DefaultTagJsonReader.apply(s)
      }
    }

  }

  test("Deserializing a serialized IR produces an equivalent IR") {
    val gens: IrGenerators = new IrGenerators {
      override val maxArgs: Int = 3
    }
    val operators =
      gens.simpleOperators ++ gens.logicOperators ++ gens.arithOperators ++ gens.setOperators ++ gens.functionOperators ++ gens.actionOperators ++ gens.temporalOperators
    val genDecl = gens.genTlaDeclButNotVar(gens.genTlaEx(operators)) _
    val prop = forAll(gens.genTlaModuleWith(genDecl)) { module =>
      val moduleJson = enc(module)
      val moduleFromJson = dec.asTlaModule(moduleJson)

      module =? moduleFromJson
    }
    check(prop, minSuccessful(500), sizeRange(7))
  }

}
