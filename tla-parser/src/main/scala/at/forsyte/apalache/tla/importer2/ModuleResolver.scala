package at.forsyte.apalache.tla.importer2

import at.forsyte.apalache.tla.imp.StandardLibrary
import util.FilenameToStream.TLAFile
import util.SimpleFilenameToStream

/**
 * Find a module by its name. If there is no such module, but Apalache has its own version of it, take this version. For
 * instance, `SequencesExt` belongs to the community modules, which users do not have to install.
 *
 * In contrast to [[at.forsyte.apalache.tla.imp.SanyNameToStream]], the original module goes first, as Apalache replaces
 * definitions after parsing, see [[ModuleRewiring]].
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
