package at.forsyte.apalache.tla.importer2

import at.forsyte.apalache.io.annotations.PrettyWriterWithAnnotations
import at.forsyte.apalache.io.annotations.store.{createAnnotationStore, AnnotationStore}
import at.forsyte.apalache.io.json.DefaultTagJsonReader
import at.forsyte.apalache.io.json.ujsonimpl.{TlaToUJson, UJsonRepresentation, UJsonToTla}
import at.forsyte.apalache.io.lir.TextLayout
import at.forsyte.apalache.tla.imp.{SanyException, SanyLoader}
import at.forsyte.apalache.tla.lir._
import at.forsyte.apalache.tla.lir.src.SourceStore

import java.io.{File, PrintWriter}
import java.nio.file.{Files, Path}

/**
 * Parse a specification, print its modules, parse the printed modules, and compare them with the original ones.
 */
object RoundTrip {

  /** A parsed module, the annotations of its declarations, and its meaning according to SANY. */
  case class Parsed(module: TlaModule, annotations: Seq[String], xml: Seq[String])

  /**
   * @param file
   *   the root module's file. The user's other modules are in the same directory.
   * @param compareXml
   *   whether to compare the modules as exported by SANY, in addition to comparing our JSON and annotations
   * @return
   *   the differences, if any; the directory containing the printed modules is retained when differences are found.
   */
  def findDifferences(file: File, compareXml: Boolean = true): Seq[String] = {
    // Do not print standard-library modules. The remaining modules are either in the same directory or in the same
    // file as the root module.
    val library = new ModuleResolver(Option(System.getenv("APALACHE_HOME")).map(_ + "/src/tla").toSeq)
    def isUserModule(name: String): Boolean =
      new File(file.getAbsoluteFile.getParentFile, name + ".tla")
        .exists() || !library.resolve(name + ".tla", true).exists()
    val (rootName, original) = parse(file, isUserModule)
    val directory = Files.createTempDirectory("roundtrip")
    original.foreach { case (name, (store, parsed)) => print(directory.resolve(name + ".tla"), store, parsed.module) }
    val differences =
      try {
        val (_, printed) = parse(directory.resolve(rootName + ".tla").toFile, original.contains)
        original.toSeq.sortBy(_._1).flatMap { case (name, (_, expected)) =>
          printed
            .get(name)
            .map(p => compare(name, expected, p._2, compareXml))
            .getOrElse(Seq(s"$name: the module is not found"))
        }
      } catch {
        case e: SanyException => Seq(s"SANY cannot parse the printed modules: ${e.getMessage}")
      }

    if (differences.isEmpty) {
      directory.toFile.listFiles().foreach(_.delete())
      directory.toFile.delete()
      differences
    } else {
      s"The printed modules are in $directory" +: differences
    }
  }

  private def compare(
      name: String,
      expected: Parsed,
      actual: Parsed,
      compareXml: Boolean): Seq[String] = {
    val json = toJson(expected.module)
    Seq(
        if (compareXml) compareLines(s"$name, XML", expected.xml, actual.xml) else None,
        compareLines(s"$name, JSON", json, toJson(actual.module)),
        compareLines(s"$name, annotations", expected.annotations, actual.annotations),
        compareLines(s"$name, reading JSON", json, toJson(fromJson(json))),
    ).flatten
  }

  def print(path: Path, annotationStore: AnnotationStore, module: TlaModule): Unit = {
    val writer = new PrintWriter(Files.newBufferedWriter(path))
    try {
      new PrettyWriterWithAnnotations(annotationStore, writer, TextLayout(), unflattened = true).write(module, List())
    } finally {
      writer.close()
    }
  }

  private def parse(file: File, isIncluded: String => Boolean): (String, Map[String, (AnnotationStore, Parsed)]) = {
    val store = createAnnotationStore()
    val translator = new ModuleTranslator(new SourceStore, store)
    val (rootName, modules) = new SanyLoader(new ModuleResolver(_)).loadFromFile(file) { node =>
      if (isIncluded(node.getName.toString)) {
        val module = translator.translate(node)
        Some((store, Parsed(module, annotationsOf(store, module.declarations), SanyXml(node))))
      } else {
        None
      }
    }
    (rootName, modules.collect { case (name, Some(parsed)) => name -> parsed })
  }

  private def annotationsOf(store: AnnotationStore, declarations: Seq[TlaDecl]): Seq[String] = {
    def ofExpr(ex: TlaEx): Seq[String] = ex match {
      case OperEx(_, args @ _*)      => args.flatMap(ofExpr)
      case LetInEx(body, decls @ _*) => annotationsOf(store, decls) ++ ofExpr(body)
      case _                         => Nil
    }
    declarations.flatMap { decl =>
      val own = store.getOrElse(decl.ID, Nil).map(a => s"${decl.name}: ${a.toPrettyString}")
      own ++ (decl match {
        case TlaOperDecl(_, _, body)    => ofExpr(body)
        case TlaInnerModuleDecl(module) => annotationsOf(store, module.declarations)
        case _                          => Nil
      })
    }
  }

  private def toJson(module: TlaModule): Seq[String] = ujson.write(TlaToUJson(module), indent = 1).split("\n").toSeq

  private def fromJson(json: Seq[String]): TlaModule =
    new UJsonToTla()(DefaultTagJsonReader).fromSingleModule(UJsonRepresentation(ujson.read(json.mkString))).get

  private def compareLines(what: String, expected: Seq[String], actual: Seq[String]): Option[String] =
    if (expected == actual) {
      None
    } else {
      val index = expected.zip(actual).indexWhere { case (e, a) => e != a } match {
        case -1 => math.min(expected.length, actual.length)
        case i  => i
      }
      def excerpt(lines: Seq[String]): String = lines.slice(index - 4, index + 3).mkString("\n")
      Some(s"$what differs in line $index. Expected:\n${excerpt(expected)}\nFound:\n${excerpt(actual)}")
    }
}
