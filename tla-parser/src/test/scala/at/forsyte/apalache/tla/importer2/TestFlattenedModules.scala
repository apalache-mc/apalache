package at.forsyte.apalache.tla.importer2

import at.forsyte.apalache.tla.imp._
import org.junit.runner.RunWith
import org.scalactic.source.Position
import org.scalatest.Tag
import org.scalatestplus.junit.JUnitRunner

/**
 * Run the tests of the package `imp` against the new importer, followed by rewiring and flattening. A few tests do not
 * apply, as the new importer gives an equivalent module of another form.
 */
trait TestsOfImp extends FlatteningTestBase {
  protected def excluded: Set[String] = Set.empty

  override protected def test(name: String, tags: Tag*)(body: => Any)(implicit pos: Position): Unit =
    if (!excluded.contains(name)) super.test(name, tags: _*)(body)
}

@RunWith(classOf[JUnitRunner])
class TestFlattenedSpecs extends TestSanyImporter with TestsOfImp {
  // imp rejects the names of subexpressions
  override protected def excluded: Set[String] = Set("subformulas")
}

@RunWith(classOf[JUnitRunner])
class TestFlattenedInstances extends TestSanyImporterInstances with TestsOfImp {
  // Where imp copies an operator into LET-IN, importer2 refers to an operator of the flat module, or it chooses another
  // name for the copy. TestModuleFlattener has tests for the same issues.
  override protected def excluded: Set[String] = Set(
      "LOCAL operator inside INSTANCE",
      "LOCAL INSTANCE resolves sibling operators in the instantiated module (#3516)",
      "INSTANCE in LET inside a LOCAL operator preserves instance names (#3517)",
  )
}

@RunWith(classOf[JUnitRunner])
class TestFlattenedStandardModules extends TestSanyImporterStandardModules with TestsOfImp {
  // the test counts the operators of Apalache's version, see TestModuleRewiring
  override protected def excluded: Set[String] = Set("EXTENDS Bags")
}

@RunWith(classOf[JUnitRunner])
class TestFlattenedAnnotations extends TestSanyImporterAnnotations with TestsOfImp {
  // imp copies the operator into LET-IN, see TestModuleFlattener
  override protected def excluded: Set[String] = Set("annotated local operator")
}
