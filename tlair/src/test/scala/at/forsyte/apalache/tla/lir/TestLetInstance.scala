package at.forsyte.apalache.tla.lir

import at.forsyte.apalache.tla.lir.UntypedPredefs._
import org.junit.runner.RunWith
import org.scalatest.funsuite.AnyFunSuite
import org.scalatestplus.junit.JUnitRunner

@RunWith(classOf[JUnitRunner])
class TestLetInstance extends AnyFunSuite {
  test("an instance survives the conversion to LET and back") {
    val instance = TlaInstanceDecl(Some("I"), List(OperParam("p")), "M", Seq("x" -> NameEx("p"), "y" -> NameEx("z")))
    LetInstance(instance) match {
      case LetInstance(converted) => assert(converted == instance)
      case decl                   => fail(s"Expected an instance, found: $decl")
    }
  }

  test("an operator is not an instance") {
    assert(LetInstance.unapply(TlaOperDecl("A", Nil, NameEx("x"))).isEmpty)
  }
}
