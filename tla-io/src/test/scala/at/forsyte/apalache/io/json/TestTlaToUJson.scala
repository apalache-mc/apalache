package at.forsyte.apalache.io.json

import at.forsyte.apalache.io.json.ujsonimpl.TlaToUJson
import at.forsyte.apalache.tla.lir.{
  NameEx, OperParam, TlaAssumeDecl, TlaConstDecl, TlaDecl, TlaEx, TlaInstanceDecl, TlaModule, TlaVarDecl, TypeTag,
}
import at.forsyte.apalache.tla.lir.convenience.tla
import at.forsyte.apalache.tla.lir.oper.{TlaFunOper, TlaSetOper}
import org.junit.runner.RunWith
import org.scalatest.BeforeAndAfterEach
import org.scalatest.funsuite.AnyFunSuite
import org.scalatestplus.junit.JUnitRunner
import at.forsyte.apalache.tla.lir.UntypedPredefs._
import at.forsyte.apalache.io.lir.TypeTagPrinter

@RunWith(classOf[JUnitRunner])
class TestTlaToUJson extends AnyFunSuite with BeforeAndAfterEach {

  implicit val ttp: TypeTagPrinter = new TypeTagPrinter {
    override def apply(tag: TypeTag): String = ""
  }
  val enc = new TlaToUJson

  val kindField = TlaToJson.kindFieldName

  def getEncVal(ex: TlaEx): ujson.Value = enc(ex).value
  def getEncVal(decl: TlaDecl): ujson.Value = enc(decl).value

  test("Basic values") {
    val int = tla.int(5).untyped()
    val str = tla.str("abc").untyped()
    val bool = tla.bool(true).untyped()

    val Seq(jsonInt, jsonStr, jsonBool) = Seq(int, str, bool).map {
      getEncVal
    }

    assert(jsonInt(kindField).str == "ValEx")
    assert(jsonInt("value")("value").num == 5)

    assert(jsonStr("value")(kindField).str == "TlaStr")
    assert(jsonStr("value")("value").str == "abc")

    assert(jsonBool("value")("value").bool == true)
  }

  test("TLA+ collections") {
    val set = tla.enumSet(tla.int(1), tla.int(2), tla.int(3)).untyped()
    val tup = tla.tuple(Seq("x", "y", "z").map(tla.str): _*).untyped()

    val Seq(jsonSeq, jsonTup) = Seq(set, tup).map {
      getEncVal
    }

    assert(jsonSeq(kindField).str == "OperEx")
    assert(jsonSeq("oper").str == TlaSetOper.enumSet.name)
    assert(jsonSeq("args").arr.size == 3)
    assert(jsonSeq("args")(1) == getEncVal(tla.int(2)))

    assert(jsonTup(kindField).str == "OperEx")
    assert(jsonTup("oper").str == TlaFunOper.tuple.name)
    assert(jsonTup("args").arr.size == 3)
    assert(jsonTup("args")(2) == getEncVal(tla.str("z")))
  }

  test("Let-In") {
    val p = tla.name("p")
    // A(p) == p + 1
    val decl = tla
      .declOp(
          "A",
          tla.plus(p, tla.int(1)),
          OperParam("p"),
      )
      .untypedOperDecl()
    // LET A(p) == p + 1
    //  IN A(0)
    val letInEx = tla.letIn(
        tla.appDecl(decl, tla.int(0)),
        decl,
    )

    val letJson = getEncVal(letInEx)

    assert(letJson(kindField).str == "LetInEx")
    assert(letJson("body") == getEncVal(tla.appDecl(decl, tla.int(0))))
    assert(letJson("decls").arr.size == 1)
    assert(letJson("decls")(0) == getEncVal(decl))

  }

  test("Non-operator declarations") {
    val x = tla.name("x")
    val constDecl = TlaConstDecl("C")
    val varDecl = TlaVarDecl("x")
    val namedAssumeDecl = TlaAssumeDecl(Some("myAssume"), tla.eql(x, tla.bool(true)))
    val unnamedAssumeDecl = TlaAssumeDecl(None, tla.eql(x, tla.bool(true)))

    val constJson = getEncVal(constDecl)
    val varJson = getEncVal(varDecl)
    val namedAssumeJson = getEncVal(namedAssumeDecl)
    val unnamedAssumeJson = getEncVal(unnamedAssumeDecl)

    assert(constJson(kindField).str == "TlaConstDecl")
    assert(constJson("name").str == constDecl.name)

    assert(varJson(kindField).str == "TlaVarDecl")
    assert(varJson("name").str == varDecl.name)

    assert(namedAssumeJson(kindField).str == "TlaAssumeDecl")
    assert(namedAssumeJson("name").str == namedAssumeDecl.name)

    assert(unnamedAssumeJson(kindField).str == "TlaAssumeDecl")
    assert(!unnamedAssumeJson.obj.contains("name"))
  }

  test("Operator declarations") {
    val A = tla.name("A")
    val b = tla.name("b")
    val p = tla.name("p")
    val T = tla.name("T")
    // T == 1
    val nullary = tla.declOp("T", tla.int(1)).untypedOperDecl()
    // T(p) == p
    val unary = tla.declOp("T", p, OperParam("p")).untypedOperDecl()
    // T(A(_),b) == A(b)
    val higherOrder = tla.declOp("T", tla.appOp(A, b), OperParam("A", 1), OperParam("b")).untypedOperDecl()
    // RECURSIVE T(_)
    // T(p) == X(p)
    val recursive = tla.declOp("T", tla.appOp(T, p), OperParam("p")).untypedOperDecl()
    recursive.isRecursive = true

    val jsons @ Seq(jsonNullary, jsonUnary, jsonHO, jsonRec) =
      Seq(nullary, unary, higherOrder, recursive).map(getEncVal)

    assert(jsons.forall { _(kindField).str == "TlaOperDecl" })
    assert(jsons.forall { _("name").str == "T" })

    assert(jsonNullary("formalParams").arr.isEmpty)
    assert(!jsonNullary("isRecursive").bool)

    assert(jsonUnary("formalParams").arr.size == 1)
    assert(jsonUnary("formalParams")(0)(kindField).str == "OperParam")
    assert(jsonUnary("formalParams")(0)("name").str == "p")
    assert(jsonUnary("formalParams")(0)("arity").num == 0)
    assert(!jsonUnary("isRecursive").bool)

    assert(jsonHO("formalParams").arr.size == 2)
    assert(jsonHO("formalParams")(0)(kindField).str == "OperParam")
    assert(jsonHO("formalParams")(0)("name").str == "A")
    assert(jsonHO("formalParams")(0)("arity").num == 1)
    assert(jsonHO("formalParams")(1)(kindField).str == "OperParam")
    assert(jsonHO("formalParams")(1)("name").str == "b")
    assert(jsonHO("formalParams")(1)("arity").num == 0)
    assert(!jsonHO("isRecursive").bool)

    assert(jsonRec("isRecursive").bool)
  }

  test("Unflattened modules") {
    val named = TlaInstanceDecl(Some("I"), List(OperParam("p")), "M", Seq("c" -> NameEx("p")), isLocal = false)
    val unnamed = TlaInstanceDecl(None, Nil, "M", Seq(), isLocal = true)

    val namedJson = getEncVal(named)
    assert(namedJson(kindField).str == "TlaInstanceDecl")
    assert(namedJson("name").str == "I")
    assert(namedJson("module").str == "M")
    assert(!namedJson("isLocal").bool)
    assert(namedJson("formalParams")(0)("name").str == "p")
    assert(namedJson("substitutions")(0)("name").str == "c")
    assert(namedJson("substitutions")(0)("value") == getEncVal(NameEx("p")))

    val unnamedJson = getEncVal(unnamed)
    assert(!unnamedJson.obj.contains("name"))
    assert(unnamedJson("isLocal").bool)

    val withExtends = enc(TlaModule("A", Seq(TlaConstDecl("N")), Seq("B", "Naturals"))).value
    assert(withExtends("extends").arr.map(_.str).toSeq == Seq("B", "Naturals"))
    // the flattened output has no "extends"
    assert(!enc(TlaModule("A", Seq(TlaConstDecl("N")))).value.obj.contains("extends"))
  }
}
