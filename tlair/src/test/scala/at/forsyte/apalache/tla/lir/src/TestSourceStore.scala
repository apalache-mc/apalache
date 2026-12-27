package at.forsyte.apalache.tla.lir.src

import at.forsyte.apalache.tla.lir.{LetInEx, TlaEx, TlaOperDecl}
import at.forsyte.apalache.tla.lir.convenience.tla
import at.forsyte.apalache.tla.lir.UntypedPredefs._
import org.junit.runner.RunWith
import org.scalatest.funsuite.AnyFunSuite
import org.scalatestplus.junit.JUnitRunner

@RunWith(classOf[JUnitRunner])
class TestSourceStore extends AnyFunSuite {
  test("basic add and find") {
    val store = new SourceStore()
    val ex: TlaEx = tla.int(1)
    val loc = SourceLocation("root", SourceRegion(1, 2, 3, 4))
    store.addRec(ex, loc)
    val foundLoc = store.find(ex.ID)
    assert(loc == foundLoc.get)
  }

  test("recursive add and find") {
    val store = new SourceStore()
    val int1: TlaEx = tla.int(1)
    val set: TlaEx = tla.enumSet(int1)
    val loc = SourceLocation("root", SourceRegion(1, 2, 3, 4))
    store.addRec(set, loc)
    val foundLoc = store.find(set.ID)
    assert(loc == foundLoc.get)
    val foundLoc2 = store.find(int1.ID)
    assert(loc == foundLoc2.get)
  }

  test("locations are not overwritten") {
    val store = new SourceStore()
    val int1: TlaEx = tla.int(1)
    val set: TlaEx = tla.enumSet(int1)
    val set2: TlaEx = tla.enumSet(set)
    val loc1 = SourceLocation("tada", SourceRegion(100, 200, 300, 400))
    val loc2 = SourceLocation("root", SourceRegion(1, 2, 3, 4))
    // the order, in which the store sees the files, should not matter
    store.addRec(tla.int(2), loc2)
    store.addRec(int1, loc1)
    store.addRec(set2, loc2)
    assert(loc2 == store.find(set2.ID).get)
    assert(loc2 == store.find(set.ID).get)
    assert(loc1 == store.find(int1.ID).get)
  }

  test("recursive add in LET-IN") {
    val store = new SourceStore()
    val body: TlaEx = tla.int(1)
    val decl = TlaOperDecl("A", Nil, body)
    val ref: TlaEx = tla.appOp(tla.name("A"))
    val loc = SourceLocation("root", SourceRegion(1, 2, 3, 4))
    store.addRec(LetInEx(ref, decl), loc)
    assert(Seq(ref.ID, decl.ID, body.ID).forall(store.find(_).contains(loc)))
  }
}
