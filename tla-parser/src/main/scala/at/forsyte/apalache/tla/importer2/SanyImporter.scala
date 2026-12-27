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
 * modules mirror the text: they retain EXTENDS and INSTANCE, preserve all names as written, and treat `@` as just a
 * name. The operators in [[Builtins]] are an exception: when S == INSTANCE Sequences, S!Len(q) becomes Len(q). The
 * names of subexpressions are another exception, see [[Relocation]].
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
   *   the name of the root module, and all modules by their names. Modules are ordered by dependency, with the root
   *   module last.
   */
  def loadFromFile(file: File): (String, SeqMap[String, TlaModule]) =
    loader.loadFromFile(file)(translator.translate)

  /**
   * Load a specification from the text of its root module and the texts of the modules that it imports.
   *
   * @return
   *   the name of the root module, and all modules by their names. Modules are ordered by dependency, with the root
   *   module last.
   */
  def loadFromSource(source: Source, aux: Seq[Source] = Seq()): (String, SeqMap[String, TlaModule]) =
    loader.loadFromSource(source, aux)(translator.translate)
}
