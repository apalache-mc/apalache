package at.forsyte.apalache.tla.importer2

import at.forsyte.apalache.tla.imp.StandardLibrary
import util.FilenameToStream.TLAFile
import util.SimpleFilenameToStream

/**
 * Find a module by its name. If no such module exists but Apalache provides its own version, use that version. For
 * example, `SequencesExt` is a community module that users do not have to install.
 *
 * Unlike [[at.forsyte.apalache.tla.imp.SanyNameToStream]], this resolver tries the original module first because
 * Apalache replaces definitions after parsing; see [[ModuleRewiring]].
 *
 * @param libraryPaths
 *   the directories to search before the standard modules of tla2tools
 */
class ModuleResolver(libraryPaths: Seq[String]) extends SimpleFilenameToStream(libraryPaths.toArray) {
  override def resolve(name: String, isModule: Boolean): TLAFile = {
    val original = super.resolve(name, isModule)
    StandardLibrary.wiredModules.get(name) match {
      case Some(apalacheName) if !original.exists() => super.resolve(apalacheName, isModule)
      case _                                        => original
    }
  }
}
