package at.forsyte.apalache.tla.passes.imp

import at.forsyte.apalache.infra.passes.Pass.{PassFailure, PassResult}
import at.forsyte.apalache.infra.{ExitCodes, PassOptionException}
import at.forsyte.apalache.io.InputSource
import at.forsyte.apalache.io.annotations.AnnotationParserError
import at.forsyte.apalache.io.annotations.store._
import at.forsyte.apalache.io.config.{CommonOptions, ModuleIoOptions}
import at.forsyte.apalache.io.json.DefaultTagJsonReader
import at.forsyte.apalache.io.json.ujsonimpl.{UJsonRepresentation, UJsonToTla}
import at.forsyte.apalache.io.lir.TlaWriterFactory
import at.forsyte.apalache.io.quint.{Quint, QuintOutput}
import at.forsyte.apalache.tla.imp.{utils, SanyException, SanyImporterException}
import at.forsyte.apalache.tla.importer2.{ModuleFlattener, ModuleRewiring, SanyImporter}
import at.forsyte.apalache.tla.lir.src.SourceStore
import at.forsyte.apalache.tla.lir.storage.ChangeListener
import at.forsyte.apalache.tla.lir.transformations.standard.DeclarationSorter
import at.forsyte.apalache.tla.lir.{CyclicDependencyError, TlaModule}
import com.google.inject.Inject
import com.typesafe.scalalogging.LazyLogging

import scala.collection.immutable.SeqMap
import scala.io.Source
import scala.util.{Failure, Success, Try}

/**
 * Parsing TLA+ code with SANY.
 *
 * @author
 *   Igor Konnov
 */
class SanyParserPassImpl @Inject() (
    val commonOptions: CommonOptions,
    val moduleIoOptions: ModuleIoOptions,
    val sourceStore: SourceStore,
    changeListener: ChangeListener,
    val annotationStore: AnnotationStore,
    val writerFactory: TlaWriterFactory)
    extends SanyParserPass with LazyLogging {

  override def name: String = "SanyParser"

  private def loadFromJsonSource(source: InputSource): PassResult = {
    import InputSource._

    def readContent(): Try[String] = {
      val result = source.readUtf8
      if (result.isSuccess) Success(result.requireValue())
      else Failure(new PassOptionException(result.errors.mkString("; ")))
    }

    val result = for {
      module <- source.format match {
        case Format.Qnt =>
          for {
            content <- readContent()
            quintOutput <- QuintOutput.read(content)
            tla <- new Quint(quintOutput).tlaModule(quintOutput.modules(0))
          } yield tla
        case Format.Json =>
          for {
            str <- readContent()
            json <- Try(UJsonRepresentation(ujson.read(str)))
            tla <- new UJsonToTla(Some(sourceStore))(DefaultTagJsonReader).fromSingleModule(json)
          } yield tla
        case _ => throw new IllegalArgumentException(s"loadFromJsonSource called with non-JSON InputSource: $source")
      }
    } yield module

    result match {
      case Success(mod) => Right(mod)
      case Failure(err) =>
        logger.error(s"  > Error parsing file ${source}")
        logger.error("  > " + err.getMessage)
        passFailure(err.getMessage, ExitCodes.ERROR_SPEC_PARSE)
    }
  }

  // load all modules of a TLA+ specification and return them together with the name of the root module
  private def loadModules(source: InputSource, annotations: AnnotationStore): (String, SeqMap[String, TlaModule]) = {
    val importer = new SanyImporter(sourceStore, annotations)
    source match {
      case InputSource.StringSource(content, aux, _) =>
        importer.loadFromSource(Source.fromString(content), aux.map(Source.fromString))
      case InputSource.FileSource(path, _) =>
        importer.loadFromFile(path.toFile)
    }
  }

  private def loadFromTlaSource(source: InputSource): PassResult = {
    // the annotation store of the passes should have only the annotations of the flat module
    val annotations = createAnnotationStore()
    val (rootName, modules) = loadModules(source, annotations)
    val rewired = new ModuleRewiring(sourceStore, annotations).rewire(rootName, modules)
    Right(new ModuleFlattener(sourceStore, annotations, annotationStore).flatten(rootName, rewired))
  }

  private def saveLoadedModule(module: TlaModule): Either[PassFailure, Unit] = {
    // save the output
    writeOut(writerFactory, module)
    // write parser output to specified destination, if requested
    utils.writeToOutput(
        module,
        commonOptions,
        moduleIoOptions.output,
        writerFactory,
        logger,
        sourceStore,
        changeListener,
    )
    Right(())
  }

  override def dependencies = Set()

  override def transformations = Set()

  override def execute(module: TlaModule): PassResult = {
    try {
      parseSource(moduleIoOptions.source)
    } catch {
      case err: SanyException         => reportErr(err.getMessage)
      case err: CyclicDependencyError => reportErr(err.getMessage)
      case err: AnnotationParserError => reportErr(s"Syntax error in annotation: ${err.getMessage()}")
    }
  }

  private def reportErr(msg: String): PassResult = {
    logger.error(s"Parsing error: ${msg}")
    passFailure(List(msg), ExitCodes.ERROR)
  }

  private def parseSource(src: InputSource): PassResult = {
    import InputSource.Format._
    for {
      rootModule <- src.format match {
        case Itf          => throw new SanyImporterException("Parsing the ITF format is not supported")
        case (Json | Qnt) => loadFromJsonSource(src)
        case Tla          => loadFromTlaSource(src)
      }
      sortedModule = DeclarationSorter.instance(rootModule)
      _ <- saveLoadedModule(sortedModule)
    } yield sortedModule

  }
}
