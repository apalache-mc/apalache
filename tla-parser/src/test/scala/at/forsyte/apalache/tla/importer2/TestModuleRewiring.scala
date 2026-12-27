package at.forsyte.apalache.tla.importer2

import at.forsyte.apalache.io.annotations.store.{createAnnotationStore, findAnnotation, AnnotationStore}
import at.forsyte.apalache.tla.lir.src.SourceStore
import at.forsyte.apalache.tla.lir.{TlaModule, TlaOperDecl}
import org.junit.runner.RunWith
import org.scalatest.BeforeAndAfter
import org.scalatest.funsuite.AnyFunSuite
import org.scalatestplus.junit.JUnitRunner

import scala.io.Source

@RunWith(classOf[JUnitRunner])
class TestModuleRewiring extends AnyFunSuite with BeforeAndAfter {
  private var sourceStore: SourceStore = _
  private var annotationStore: AnnotationStore = _

  before {
    sourceStore = new SourceStore
    annotationStore = createAnnotationStore()
  }

  test("replace the definitions of a standard module") {
    val modules = rewire("---- MODULE Root ----\nEXTENDS TLC\nA == 1 :> 2\n====")
    val smiley = findOperator(modules("TLC"), ":>").get
    assert(findAnnotation(annotationStore, smiley.ID, "type").nonEmpty)
    assert(sourceStore.find(smiley.ID).get.filename == "__rewire_tlc_in_apalache")
  }

  test("add the modules that the new definitions need, but hide them") {
    val modules = rewire("---- MODULE Root ----\nEXTENDS Sequences\nA == SelectSeq(<<1>>, LAMBDA x: x = 1)\n====")
    assert(modules.contains("__apalache_folds"))
    val exported = SymbolTable.ofModules(modules)("Sequences").exported.map(_.name)
    assert(exported.contains("SelectSeq"))
    assert(!exported.contains("__ApalacheFoldSeq"))
  }

  test("a rewired module exports the operators of the original module") {
    val modules = rewire(
        """---- MODULE Root ----
          |EXTENDS Bags
          |A(B, C) == <<IsABag(B), BagToSet(B), SetToBag(B), BagIn(1, B), EmptyBag, B (+) C, B (-) C, BagUnion(B),
          |  B \sqsubseteq C, SubBag(B), BagOfAll(LAMBDA x: x, B), BagCardinality(B), CopiesIn(1, B)>>
          |====""".stripMargin
    )
    val exported = SymbolTable.ofModules(modules)("Bags").exported.map(_.name).toSet
    val expected = Set(
        "IsABag",
        "BagToSet",
        "SetToBag",
        "BagIn",
        "EmptyBag",
        "\\oplus",
        "\\ominus",
        "BagUnion",
        "\\sqsubseteq",
        "SubBag",
        "BagOfAll",
        "BagCardinality",
        "CopiesIn",
    )
    assert(expected.subsetOf(exported))
    assert(!exported.contains("Sum"))
    assert(modules("Bags").operDeclarations.filterNot(_.isLocal).map(_.name).toSet == expected)
  }

  // the text of a community module that has more operators than the module by Apalache
  private val functions =
    """---- MODULE Functions ----
      |Range(f) == { f[x]: x \in DOMAIN f }
      |Restrict(f, S, extra) == f
      |LOCAL Helper(f) == DOMAIN f
      |Used(f) == Helper(f)
      |Unused(f) == DOMAIN f
      |====""".stripMargin

  test("keep the other definitions only if they are used") {
    val modules = rewire("---- MODULE Root ----\nEXTENDS Functions\nA(f) == <<Range(f), Used(f)>>\n====", functions)
    val rewired = modules("Functions")
    def fileOf(name: String): Option[String] =
      findOperator(rewired, name).flatMap(d => sourceStore.find(d.ID)).map(_.filename)
    assert(fileOf("Range").contains("__rewire_functions_in_apalache"))
    assert(fileOf("Used").contains("Functions"))
    assert(fileOf("Helper").contains("Functions"))
    assert(findOperator(rewired, "Unused").isEmpty)
    // Apalache has Restrict with another number of parameters, so it does not replace this one
    assert(rewired.operDeclarations.filterNot(_.isLocal).map(_.name).toSet == Set("Range", "Used"))
  }

  test("a module that only has the same name as a community module") {
    val folds = "---- MODULE Folds ----\nFold(x) == x\n===="
    val modules = rewire("---- MODULE Root ----\nEXTENDS Folds\nA == Fold(1)\n====", folds)
    assert(modules("Folds").declarations.map(_.name) == Seq("Fold"))
  }

  test("the root module is not rewired") {
    val modules = rewire(functions)
    assert(findOperator(modules("Functions"), "Unused").nonEmpty)
  }

  private def rewire(root: String, aux: String*): Map[String, TlaModule] = {
    val (rootName, modules) = new SanyImporter(sourceStore, annotationStore)
      .loadFromSource(Source.fromString(root), aux.map(Source.fromString))
    new ModuleRewiring(sourceStore, annotationStore).rewire(rootName, modules)
  }

  private def findOperator(module: TlaModule, name: String): Option[TlaOperDecl] =
    module.operDeclarations.find(_.name == name)
}
