package at.forsyte.apalache.tla.importer2

import at.forsyte.apalache.io.annotations.store.{createAnnotationStore, AnnotationStore}
import at.forsyte.apalache.tla.imp
import at.forsyte.apalache.tla.lir.TlaModule
import at.forsyte.apalache.tla.lir.src.SourceStore

import java.io.File
import scala.io.Source

/** Run the tests against [[FlatteningImporter]]. */
trait FlatteningTestBase extends imp.SanyImporterTestBase {
  override protected def newImporter(sourceStore: SourceStore, annotationStore: AnnotationStore): imp.SanyImporter =
    new FlatteningImporter(sourceStore, annotationStore)
}

/** Import, rewire, and flatten. The interface is the same as in the package `imp`, so we can run its tests. */
class FlatteningImporter(sourceStore: SourceStore, annotationStore: AnnotationStore)
    extends imp.SanyImporter(sourceStore, annotationStore) {
  private val originalAnnotations = createAnnotationStore()
  private val importer = new SanyImporter(sourceStore, originalAnnotations)
  private val rewiring = new ModuleRewiring(sourceStore, originalAnnotations)
  private val flattener = new ModuleFlattener(sourceStore, originalAnnotations, annotationStore)

  override def loadFromFile(file: File): (String, Map[String, TlaModule]) = flattenAll(importer.loadFromFile(file))

  override def loadFromSource(source: Source, aux: Seq[Source] = Seq()): (String, Map[String, TlaModule]) =
    flattenAll(importer.loadFromSource(source, aux))

  private def flattenAll(rootAndModules: (String, Map[String, TlaModule])): (String, Map[String, TlaModule]) = {
    val (rootName, modules) = rootAndModules
    val rewired = rewiring.rewire(rootName, modules)
    (rootName, rewired.map { case (name, _) => name -> flattener.flatten(name, rewired) })
  }
}
