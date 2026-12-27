package at.forsyte.apalache.tla.imp

import com.typesafe.scalalogging.LazyLogging
import org.apache.commons.io.output.WriterOutputStream
import tla2sany.drivers.{FrontEndException, SANY, SanyExitCode, SanySettings}
import tla2sany.modanalyzer.SpecObj
import tla2sany.output.{LogLevel, SimpleSanyOutput}
import tla2sany.semantic.{Errors, ModuleNode}
import util.{FilenameToStream, ToolIO}

import java.io._
import java.nio.charset.StandardCharsets
import java.nio.file.Files
import scala.collection.immutable.SeqMap
import scala.io.Source
import scala.util.{Failure, Success, Try}

// The SANY parser is not thread-safe. This singleton object is used to create a
// mutex around its execution.
//
// We use the `synchronized` method of `AnyRef` to manage our mutex. See
//
//  - https://twitter.github.io/scala_school/concurrency.html#danger
//  - https://www.scala-lang.org/api/current/scala/AnyRef.html#synchronized[T0](x$1:=%3ET0):T0
//
// For more context on SANY's concurrency issues, see https://github.com/apalache-mc/apalache/issues/1963
//
// All invocations of SANY should go through a synchronized method in this object.
object SANYSyncWrapper {

  /** Serialize setup and execution that touches SANY's process-global state. */
  def withLock[A](body: => A): A = this.synchronized(body)

  /**
   * Run SANY setup and parsing with a restricted user directory, restoring the process-global setting afterwards.
   */
  def withUserDir[A](directory: String)(body: => A): A = this.synchronized {
    val previous = ToolIO.getUserDir
    ToolIO.setUserDir(directory)
    try body
    finally ToolIO.setUserDir(previous)
  }

  def loadSpecObject(specObj: SpecObj, file: File, errBuf: Writer): SanyExitCode = {
    withLock {
      val outStream = WriterOutputStream
        .builder()
        .setWriter(errBuf)
        .setCharset(StandardCharsets.UTF_8)
        .get()
      val out = new SimpleSanyOutput(
          new PrintStream(outStream),
          LogLevel.INFO,
      )
      try {
        SANY
          .parse(
              specObj,
              file.getAbsolutePath,
              out,
              SanySettings.defaultSettings(),
          )
      } catch {
        case e: FrontEndException =>
          val sanyOutput = errBuf.toString
          val cause = Option(e.getMessage).getOrElse(e.toString)
          val message =
            if (sanyOutput.isBlank) {
              cause
            } else {
              s"$cause\n$sanyOutput"
            }
          throw new SanyAbortException(message)
      }
    }
  }
}

/**
 * Run SANY and translate the modules that it has parsed. This class deals with files, library paths, and SANY errors.
 * Translation is delegated to the importers.
 *
 * @param newResolver
 *   given the directories to search, create a resolver that finds a file by the module name
 *
 * @author
 *   Igor Konnov, Thomas Pani, Shon Feder
 */
class SanyLoader(newResolver: Seq[String] => FilenameToStream) extends LazyLogging {

  /**
   * Load a TLA+ specification from a file by calling SANY.
   *
   * @param file
   *   an input file
   * @param translate
   *   the translation of a module, which is called for the root module and for the modules that it imports
   * @return
   *   the pair (the root module name, the translated modules by their names). Modules are ordered by dependency, with
   *   imported modules preceding their importers and the root module last.
   */
  def loadFromFile[T](file: File)(translate: ModuleNode => T): (String, SeqMap[String, T]) = {
    if (Files.size(file.toPath) == 0) {
      throw new SanyImporterException("No root module defined in file")
    }

    // Resolver construction reads ToolIO.userDir. Keep it under the same lock as SANY parsing so an in-memory parse
    // can temporarily restrict that process-global value without racing a file-based parse.
    SANYSyncWrapper.withLock {
      // create a string buffer to write SANY's error messages
      // use `toString()` to retrieve the error messages
      val errBuf = new StringWriter()

      // Construct library lookup path:
      //   1. Include the file's parent directory
      val parentDirPath = file.getAbsoluteFile().getParent() match {
        case null                  => Nil
        case parentDirPath: String => Seq(parentDirPath)
      }
      //   2. Patch in Apalache standard library.
      //      When running Apalache from the fat JAR, these TLA+ modules are baked into the JAR.
      //      Otherwise (e.g., running from `sbt`, an IDE, for unit tests), we include the standard library path for
      //      lookup from the filesystem.
      val standardLibraryPath = {
        // Test if running from fat JAR; see also `build.sbt` and [[StandardLibrary.wiredModules]]
        if (this.getClass().getClassLoader().getResource("tla2sany/StandardModules/Apalache.tla") != null) {
          // Running from fat JAR with standard library baked in (in `build.sbt`).
          // SANY looks up modules from the JAR as part of its base path, no need to adjust the lookup paths.
          Nil
        } else {
          // Running from outside the fat JAR, we don't have a standard library bundled.
          // Add $APALACHE_HOME/src/tla/ to lookup paths.
          System.getenv("APALACHE_HOME") match {
            // Warn if environment variable APALACHE_HOME is not set
            case null =>
              logger.warn("Not running from fat JAR and APALACHE_HOME is not set;")
              logger.warn("will not be able to find the Apalache standard library.")
              Nil
            case apalacheHome: String => Seq(s"${apalacheHome}/src/tla")
          }
        }
      }
      val libraryPaths = parentDirPath ++ standardLibraryPath

      // Set a unique tmpdir to avoid a race condition in SANY
      // TODO: RM once https://github.com/tlaplus/tlaplus/issues/688 is fixed
      System.setProperty("java.io.tmpdir", sanyTempDir().toString())

      // call SANY
      val specObj = new SpecObj(file.getAbsolutePath, newResolver(libraryPaths))
      val sanyExitCode = SANYSyncWrapper.loadSpecObject(specObj, file, errBuf)

      // abort on errors
      throwOnError(specObj, sanyExitCode)
      // do the translation
      val modmap = specObj.getExternalModuleTable.getModuleNodes.map(n => n.getName.toString -> translate(n)).to(SeqMap)

      specObj.getName match {
        case null => throw new SanyImporterException("No root module defined in file")
        case name => (name, modmap)
      }
    }
  }

  /**
   * Load a TLA+ specification from a text source, possibly including auxiliary modules needed for imports. This method
   * writes the sources to temporary files before calling SANY.
   *
   * @param source
   *   the text source for the root module
   * @param aux
   *   the text sources for any auxiliary modules
   * @param translate
   *   the translation of a module, which is called for the root module and for the modules that it imports
   * @return
   *   the pair (the root module name, the translated modules by their names). Modules are ordered by dependency, with
   *   imported modules preceding their importers and the root module last.
   */
  def loadFromSource[T](source: Source, aux: Seq[Source])(translate: ModuleNode => T): (String, SeqMap[String, T]) = {
    val tempDir = sanyTempDir()
    val nameAndModule = for {
      (rootName, rootFile) <- saveTlaFile(tempDir, source)
      // Save the auxiliary modules to files and get just their module names.
      // If an error occurs, the first one is captured in a `Try`.
      savedModuleNames <- Try(aux.map(saveTlaFile(tempDir, _).map(_._1).get))
      _ <- ensureModuleNamesAreUnique(rootName +: savedModuleNames)
      // SimpleFilenameToStream searches ToolIO.userDir before the supplied library paths. Point it at the directory
      // containing only the request's root and auxiliary modules so in-memory input cannot import from the process cwd.
      result <- Try(SANYSyncWrapper.withUserDir(tempDir.getAbsolutePath) {
        loadFromFile(rootFile)(translate)
      })
    } yield result
    tempDir.delete()
    // Raise any errors previously captured in the `Try`
    nameAndModule.get
  }

  // Create a unique temp directory for use by the SANY importer
  private def sanyTempDir() = Files.createTempDirectory("sanyimp").toFile

  private def ensureModuleNamesAreUnique(moduleNames: Seq[String]): Try[Unit] = {
    val duplicateNames = moduleNames.groupBy(identity).filter(_._2.size > 1)
    if (duplicateNames.isEmpty) {
      Success(())
    } else {
      Failure(new SanyImporterException(
              s"Modules with duplicate names were supplied when loading from sources: ${duplicateNames.keySet}"))
    }
  }

  // Regex to match the module line and capture the module name
  private val MODULE_LINE_RE = """\s*-+ +MODULE +(\w*) -+\s*""".r

  // Try to extract the name of a module from the source specifying the module.
  //
  // This function copies the Source [s] and doesn't consume it.
  private def moduleNameOfSource(s: Source): Try[String] = {
    // Copy the source so we don't consume iterator
    val copy = s.reset()
    for {
      lines <- Try(copy.getLines()).recoverWith(e =>
        Failure(new FileNotFoundException("Source not found: " + e.getMessage)))
      firstLine = lines.nextOption().getOrElse("")
      moduleName <- (Iterator(firstLine) ++ lines).find(MODULE_LINE_RE.matches(_)) match {
        case Some(MODULE_LINE_RE(name)) => Success(name)
        case _                          =>
          Failure(
              new SanyImporterException(s"No module name found in source for module beginning with line ${firstLine}"))
      }
    } yield moduleName
  }

  private def saveTlaFile(dir: File, source: Source): Try[(String, File)] =
    for {
      moduleName <- moduleNameOfSource(source)
      tempFile = new File(dir, moduleName + ".tla")
      // write the contents to a temporary file
      pw = new PrintWriter(Files.newBufferedWriter(tempFile.toPath, StandardCharsets.UTF_8))
      _ <- {
        // Stash the try result so we can close the pw before bailing if anything goes wrong
        val result = Try(source.getLines().foreach(pw.println(_)))
        pw.close()
        result
      }
    } yield (moduleName, tempFile)

  private def throwOnError(specObj: SpecObj, sanyExitCode: SanyExitCode): Unit = {
    val parseErrors = specObj.getParseErrors
    if (parseErrors.isFailure) {
      throw new SanySyntaxException(formatSanyErrors("Syntax errors", parseErrors))
    }
    val semanticErrors = specObj.getSemanticErrors
    if (semanticErrors.isFailure) {
      throw new SanySemanticException(formatSanyErrors("Semantic errors", semanticErrors))
    }
    if (sanyExitCode != SanyExitCode.OK) {
      throw new SanyException(
          "Unknown SANY error (exit code=%s)".format(sanyExitCode)
      )
    }
    // the error level is above zero, so SANY failed for an unknown reason
    if (specObj.getErrorLevel > 0) {
      throw new SanyException(
          "Unknown SANY error (error level=%d)".format(specObj.getErrorLevel)
      )
    }
  }

  private def formatSanyErrors(header: String, errors: Errors): String = {
    val details = errors.toString.trim match {
      case "" => errors.getErrors.mkString("\n\n")
      case s  => s
    }
    s"$header:\n\n$details"
  }
}
