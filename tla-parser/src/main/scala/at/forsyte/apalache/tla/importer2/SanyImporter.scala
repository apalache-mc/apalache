package at.forsyte.apalache.tla.importer2

import at.forsyte.apalache.io.annotations.store._
import at.forsyte.apalache.tla.imp.SanyLoader
import at.forsyte.apalache.tla.lir.TlaModule
import at.forsyte.apalache.tla.lir.src.SourceStore

import java.io.File
import scala.collection.immutable.SeqMap
import scala.io.Source

/**
 * Parse a specification with SANY and translate its modules into the intermediate representation. The translated
 * modules mirror the text: They have EXTENDS and INSTANCE, all names are as in the specification, and `@` is just a
 * name.
 *
 * To obtain a single module that Apalache can check, pass the result through [[ModuleRewiring]] and
 * [[ModuleFlattener]].
 *
 * @author
 *   Igor Konnov
 */
class SanyImporter(sourceStore: SourceStore, annotationStore: AnnotationStore) {
  private val loader = new SanyLoader(new ModuleResolver(_))
  private val translator = new ModuleTranslator(sourceStore, annotationStore)

  /**
   * Load a specification from a file.
   *
   * @return
   *   the name of the root module, and all modules by their names. Every module goes after the modules that it imports.
   */
  def loadFromFile(file: File): (String, SeqMap[String, TlaModule]) =
    loader.loadFromFile(file)(translator.translate)

  /**
   * Load a specification from the text of its root module and the texts of the modules that it imports.
   *
   * @return
   *   the name of the root module, and all modules by their names. Every module goes after the modules that it imports.
   */
  def loadFromSource(source: Source, aux: Seq[Source] = Seq()): (String, SeqMap[String, TlaModule]) =
    loader.loadFromSource(source, aux)(translator.translate)
}
