package at.forsyte.apalache.tla.lir.src

import at.forsyte.apalache.tla.lir.storage.SourceMap
import at.forsyte.apalache.tla.lir.transformations.TransformationListener
import at.forsyte.apalache.tla.lir.{LetInEx, OperEx, TlaDecl, TlaEx, UID}
import com.google.inject.Singleton
import com.typesafe.scalalogging.LazyLogging

import scala.collection.mutable

/**
 * <p>This class maps expression identifiers to regions of source. It maintains the following invariant: If e2 is a
 * subexpression of e1, then region(e2.id) is inside of region(e1.id). This class assumes that the TLA+ expressions have
 * been assigned identifiers.</p>
 *
 * <p>This is the least wasteful implementation that came to my mind. More importantly, it is designed in such a way
 * that there are no gaps in the source code information, that is, if we store the source location of an expression,
 * then we also store the source location of every its subexpression.</p>
 *
 * @author
 *   Igor Konnov
 */
@Singleton
class SourceStore extends TransformationListener with LazyLogging {

  /**
   * A mapping from a filenames to an index in trees. This map is typically quite small.
   */
  private val filenameToIndex: mutable.Map[String, Int] = mutable.HashMap()

  /**
   * An inverse mapping of filenameToIndex.
   */
  private val indexToFilename: mutable.Map[Int, String] = mutable.HashMap()

  /**
   * A sequence of region trees, one per filename. The following invariant is maintained: filenames.size == trees.size.
   */
  private var trees: Seq[RegionTree] = Seq()

  /**
   * A mapping from an expression ID to a file index and a region index within that file.
   */
  private val idToRegion: mutable.Map[UID, (Int, Int)] = mutable.HashMap()

  /**
   * Propagate the source data from the original expression to its replacement
   * @param originEx
   *   the original expression
   * @param newEx
   *   its replacement
   */
  override def onTransformation(originEx: TlaEx, newEx: TlaEx): Unit = {
    if (originEx.ID != newEx.ID) {
      find(originEx.ID) match {
        case Some(loc) => addRec(newEx, loc)
        case None      =>
        // FIXME: throw this exception as soon as we fix the source tracking
        /*
        throw new IllegalArgumentException("The original expression (UID = %s) does not have source data: %s"
          .format(originEx.ID, originEx))
         */
      }
    }
  }

  override def onDeclTransformation(originalDecl: TlaDecl, newDecl: TlaDecl): Unit = {
    if (originalDecl.ID != newDecl.ID) {
      find(originalDecl.ID) match {
        case Some(loc) =>
          add(newDecl.ID, loc)

        case None =>
          ()
      }
    }
  }

  /**
   * Label an expression id with a source location. Unless you are sure about using this method, use addRec instead.
   *
   * @param id
   *   a valid expression identifier
   * @param location
   *   a source location
   */
  def add(id: UID, location: SourceLocation): Unit = {
    idToRegion.update(id, addRegion(location))
  }

  /**
   * Label an expression and all of its yet unlabelled subexpressions with a source location (assuming that you are
   * using addRec only). This method does not visit subexpressions that are already labelled with source location. So it
   * may miss deep subexpressions that are hidden under already labelled subexpressions.
   *
   * @param rootEx
   *   an expressio
   * @param location
   *   a source location
   */
  def addRec(rootEx: TlaEx, location: SourceLocation): TlaEx = {
    val region = addRegion(location)
    def add(ex: TlaEx): Unit = {
      if (!idToRegion.contains(ex.ID)) {
        idToRegion += ex.ID -> region
        ex match {
          case OperEx(_, args @ _*)      => args.foreach(add)
          case LetInEx(body, decls @ _*) =>
            decls.foreach { d =>
              idToRegion.getOrElseUpdate(d.ID, region)
              add(d.body)
            }
            add(body)
          case _ => ()
        }
      } // else: this subexpression has been labelled with the region already, skip
    }
    add(rootEx)
    rootEx
  }

  private def addRegion(loc: SourceLocation): Tuple2[Int, Int] = {
    val filenameIndex = getOrCreateFilenameIndex(loc.filename)
    val regionIndex = trees(filenameIndex).add(loc.region)
    (filenameIndex, regionIndex)
  }

  def find(id: UID): Option[SourceLocation] = {
    idToRegion.get(id).map { case (filenameIndex, regionIndex) =>
      SourceLocation(indexToFilename(filenameIndex), trees(filenameIndex)(regionIndex))
    }
  }

  /**
   * Behaves as find, but also logs a warning when find returns None.
   * @param id
   *   an expression identifier
   * @return
   *   Some(location), when the expression has source information, and None otherwise
   */
  def findOrWarn(id: UID): Option[SourceLocation] = {
    find(id) match {
      case some @ Some(_) => some
      case None           =>
        logger.warn(s"No source location for expression $id")
        None
    }
  }

  def contains(id: UID): Boolean = {
    find(id).isDefined
  }

  private def getOrCreateFilenameIndex(filename: String): Int = {
    filenameToIndex.get(filename) match {
      case Some(index) =>
        index

      case None =>
        val newIndex = trees.size
        filenameToIndex += (filename -> newIndex)
        indexToFilename += (newIndex -> filename)
        trees :+= new RegionTree()
        newIndex
    }
  }

  def makeSourceMap: SourceMap = idToRegion.keys.map(id => id -> find(id).get).toMap
}
