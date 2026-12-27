package at.forsyte.apalache.tla.imp

import at.forsyte.apalache.io.annotations.store._
import at.forsyte.apalache.tla.lir.src.SourceStore
import at.forsyte.apalache.tla.lir.TlaModule
import tla2sany.semantic.ModuleNode

import java.io.File
import scala.io.Source

/**
 * This is the entry point for parsing TLA+ code with SANY and constructing an intermediate representation.
 *
 * @author
 *   Igor Konnov, Thomas Pani, Shon Feder
 */
class SanyImporter(sourceStore: SourceStore, annotationStore: AnnotationStore) {
  private val loader = new SanyLoader(SanyNameToStream(_))

  /**
   * Load a TLA+ specification from a file by calling SANY.
   *
   * @param file
   *   an input file
   * @return
   *   the pair (the root module name, a map of modules)
   */
  def loadFromFile(file: File): (String, Map[String, TlaModule]) = loader.loadFromFile(file)(translate)

  /**
   * Load a TLA+ specification from a text source, possibly including auxiliary modules needed for imports.
   *
   * @param source
   *   the text source for the root module
   * @param aux
   *   the text sources for any auxiliary modules
   * @return
   *   the pair (the root module name, a map of modules)
   */
  def loadFromSource(source: Source, aux: Seq[Source] = Seq()): (String, Map[String, TlaModule]) =
    loader.loadFromSource(source, aux)(translate)

  private def translate(node: ModuleNode): TlaModule =
    ModuleTranslator(sourceStore, annotationStore).translate(node)
}
