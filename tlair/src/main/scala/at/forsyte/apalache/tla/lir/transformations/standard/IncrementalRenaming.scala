package at.forsyte.apalache.tla.lir.transformations.standard

import at.forsyte.apalache.tla.lir._
import at.forsyte.apalache.tla.lir.oper.{TlaBoolOper, TlaFunOper, TlaOper, TlaSetOper}
import at.forsyte.apalache.tla.lir.transformations.{
  TlaDeclTransformation, TlaExTransformation, TlaModuleTransformation, TransformationTracker,
}

import com.google.inject.{Inject, Singleton}
import scala.annotation.tailrec
import scala.collection.immutable.HashMap

// Igor @ 07.11.2019: refactoring needed
// TODO: move object after class
// TODO: move private methods after the public methods
// TODO: add comments

object IncrementalRenaming {
  private val separator: String = "$"

  /**
   * makeName( x, i ) constructs the representation of x_i, as recognized by the renaming methods.
   */
  def makeName(base: String, ctr: Int): String = s"$base$separator$ctr"

  type counterMapType = Map[String, Int]

  /**
   * Attempts to read a variable name as a (base,counter) pair. The last separator introduces the counter, so the base
   * itself may contain separators. Names without a numeric suffix return None. Otherwise, this method has the property
   * parseName( makeName( a, b ) ) = Some( (a,b) ).
   */
  def parseName(name: String): Option[(String, Int)] = {
    val index = name.lastIndexOf(separator)
    if (index < 0) {
      None
    } else {
      val counter = name.substring(index + 1)
      if (counter.nonEmpty && counter.forall(_.isDigit)) {
        counter.toIntOption.map(ctr => (name.substring(0, index), ctr))
      } else {
        None
      }
    }
  }

  /**
   * Attempts to read the base-name of a variable. Has the following property: getBase( makeName( a, b ) ) = a
   */
  def getBase(name: String): String = parseName(name).map(_._1).getOrElse(name)

  /**
   * Merges two maps of type `counterMapType`. The new map has the following properties: 1) \A k \in m1.keys \ m2.keys .
   * mergeNameCounters( b )( m1, m2 )[k] = m1[k] 2) \A k \in m2.keys \ m1.keys . mergeNameCounters( b )( m1, m2 )[k] =
   * m2[k] 3) \A k \in m1.keys \cap m2.keys . mergeNameCounters( b )( m1, m2 )[k] = IF b THEN max(m1[k],m2[k]) ELSE
   * min(m1[k],m2[k])
   */
  def mergeNameCounters(takeMax: Boolean)(m1: counterMapType, m2: counterMapType): counterMapType = {
    val selectorFun: (Int, Int) => Int = if (takeMax) math.max else math.min
    m2.foldLeft(m1) { case (m, (k, v)) =>
      m + (k -> selectorFun(m1.getOrElse(k, v), v))
    }
  }

  /**
   * Computes a map of type `counterMapType`, that maps each base name n to the largest, if `takeMax` = true, or the
   * smallest, if `takeMax` = false, counter k, for which a NameEx( makeName( n, k ) ) appears in a subexpression of
   * `ex`.
   */
  def nameCounterMapFromEx(takeMax: Boolean)(ex: TlaEx): counterMapType = ex match {
    case NameEx(n) =>
      parseName(n) match {
        case Some((base, ctr)) => Map(base -> ctr)
        case None              => Map.empty // No need to store n -> 0
      }

    case OperEx(_, args @ _*) =>
      args.map(nameCounterMapFromEx(takeMax)).foldLeft(Map.empty[String, Int]) {
        mergeNameCounters(takeMax)
      }

    case LetInEx(body, defs @ _*) =>
      defs.map(nameCounterMapFromDecl(takeMax)).foldLeft(nameCounterMapFromEx(takeMax)(body)) {
        mergeNameCounters(takeMax)
      }

    case _ => Map.empty
  }

  /**
   * For a given TlaOperDecl d, computes nameCounterMapFromEx( d.body ), extended with entries for the formal parmeters
   * and the name of d.
   */
  def nameCounterMapFromDecl(takeMax: Boolean)(decl: TlaDecl): counterMapType = decl match {
    case TlaOperDecl(name, params, body) =>
      val nameAndParamMap = (parseName(name) ++: params.flatMap(p => parseName(p.name))).toMap
      val bodyMap = nameCounterMapFromEx(takeMax)(body)
      mergeNameCounters(takeMax)(bodyMap, nameAndParamMap)
    case _ => Map.empty
  }

  /**
   * Computes then merges maps for all declarations.
   */
  def nameCounterMapFromDecls(takeMax: Boolean)(decls: Iterable[TlaDecl]): counterMapType =
    decls.map(nameCounterMapFromDecl(takeMax)).foldLeft(Map.empty[String, Int]) {
      mergeNameCounters(takeMax)
    }

  /**
   * If `name` is of the form makeName( a, b ) and offsets contains a, returns makeName( a, b - offsets[a] ), otherwise
   * returns `name`. Throws if b - offsets[a] <= 0.
   */
  def offsetName(offsets: counterMapType)(name: String): String = parseName(name) match {
    case Some((base, ctr)) =>
      offsets.getOrElse(base, 0) match {
        case 0 => name
        case j =>
          val newCtr = ctr - j
          assert(newCtr > 0)
          makeName(base, newCtr)
      }
    case None => name
  }
}

/**
 * Unlike Renaming, IncrementalRenaming is intended to maintain concise names under arbitrary re-application
 */
@Singleton
class IncrementalRenaming @Inject() (tracker: TransformationTracker) extends TlaExTransformation {

  import IncrementalRenaming._

  private var nameCounters: Map[String, Int] = HashMap.empty[String, Int]
  // Names in the input are not necessarily produced by this renaming convention. In particular, they may contain '$'
  // for an unrelated reason. Keep them opaque during normalization, and never generate a conflicting name.
  private var preExistingNames: Set[String] = Set.empty
  private var generatedNames: Set[String] = Set.empty

  /**
   * Incrementally rename all declarations in a module, so every variable is declared only once.
   */
  def renameInModule: TlaModuleTransformation = { mod =>
    TlaModule(mod.name, syncAndNormalizeDs(mod.declarations).toSeq)
  }

  private def collectAllNames(ex: TlaEx): Set[String] = ex match {
    case NameEx(name) => Set(name)

    case OperEx(_, args @ _*) =>
      args.flatMap(collectAllNames).toSet

    case LetInEx(body, defs @ _*) =>
      val declNames = defs.flatMap { d =>
        Set(d.name) ++ d.formalParams.map(_.name) ++ collectAllNames(d.body)
      }
      collectAllNames(body) ++ declNames

    case _ => Set.empty
  }

  /**
   * Generates the next unique name with the given base, avoiding both input names and names generated earlier.
   */
  private def getNextUnique(base: String): String = {
    @tailrec
    def next(counter: Int): String = {
      val candidate = makeName(base, counter)
      nameCounters += base -> counter
      if (preExistingNames.contains(candidate) || generatedNames.contains(candidate)) {
        next(counter + 1)
      } else {
        generatedNames += candidate
        candidate
      }
    }

    next(1 + nameCounters.getOrElse(base, 0))
  }

  /**
   * Safety wrapper, ensures getNextUnique is always called with the base name
   */
  private def getNextUniqueFromBase(name: String) = getNextUnique(getBase(name))

  private def rename(alreadyRenamed: Map[String, String]): TlaExTransformation = tracker.trackEx {
    case ex @ NameEx(name) =>
      // If a name has been marked for replacement (i.e. is an entry in alreadyRenamed)
      // we simply substitute in the pre-computed new name
      if (alreadyRenamed.contains(name))
        tracker.hold(ex, NameEx(alreadyRenamed(name))(ex.typeTag))
      else
        ex

    // Certain operators introduce new bound variables
    case opex @ OperEx(op, nex @ NameEx(name), otherArgs @ _*)
        if op == TlaSetOper.filter
          || op == TlaBoolOper.exists || op == TlaBoolOper.forall
          || op == TlaOper.chooseBounded || op == TlaOper.chooseUnbounded =>
      // We compute a unique name for the given base and store it in alreadyRenamed.
      // Recursive calls to subexpressions will take care of all the replacements,
      // where the bound variable appears
      val newName = getNextUniqueFromBase(name)
      val newRenamed = alreadyRenamed + (name -> newName)
      val newArgs = otherArgs.map(rename(newRenamed))
      val trackedName = tracker.hold(nex, NameEx(newName)(nex.typeTag))
      OperEx(op, trackedName +: newArgs: _*)(opex.typeTag)

    // Certain operators introduce several bound variables at once
    case opex @ OperEx(op, result, varsAndSets @ _*)
        if op == TlaSetOper.map || op == TlaFunOper.funDef || op == TlaFunOper.recFunDef =>
      // From the syntax we know that evey even-indexed subexpression is a variable name
      val names = varsAndSets.zipWithIndex.collect { case (e: NameEx, i) if i % 2 == 0 => e }

      // Sanity check
      if (2 * names.length != varsAndSets.length) {
        throw new MalformedTlaError("Expected %d names".format(varsAndSets.length / 2), opex)
      }

      // Just as in the single-variable case, we assign a new name for each bound variable
      val newRenamed = names.map(_.name).foldLeft(alreadyRenamed) { case (m, n) =>
        m + (n -> getNextUniqueFromBase(n))
      }

      // And recurse
      val newArgs = (result +: varsAndSets).map {
        rename(newRenamed)
      }

      OperEx(op, newArgs: _*)(opex.typeTag)

    // All other operators don't introduce any variables, so we just recurse
    case ex @ OperEx(op, args @ _*) =>
      val newArgs = args.map(rename(alreadyRenamed))
      if (args == newArgs) ex
      else OperEx(op, newArgs: _*)(ex.typeTag)

    // LET-IN operators introduce operator names (and potentially parameter names), which
    // we rename the same way as bound variables
    case letInEx @ LetInEx(body, defs @ _*) =>
      val opersAndFParamsNameMap = (defs.flatMap {
        // For each operator the name and all parameters are assigned new names
        case TlaOperDecl(n, params, _) =>
          (n -> getNextUniqueFromBase(n)) +: (params.map { p =>
            val pName = p.name
            pName -> getNextUniqueFromBase(pName)
          })
      }).toMap

      val newRenamed = alreadyRenamed ++ opersAndFParamsNameMap

      val newRenaming = rename(newRenamed)

      // Having computed the new names, we have to change the declarations and use the precomputed new names
      def xform: TlaOperDecl => TlaOperDecl =
        tracker.trackOperDecl { case d @ TlaOperDecl(n, ps, b) =>
          // Copy preserves typeTag and .isRecursive
          d.copy(
              name = opersAndFParamsNameMap(n),
              formalParams = ps.map { case OperParam(p, a) =>
                OperParam(opersAndFParamsNameMap(p), a)
              },
              // We recurse over operator bodies, because newRenamed contains parameter
              // and operator renamings
              body = newRenaming(b),
          )
        }

      val newDefs = defs.map(xform)

      // Finally, we recurse on the body
      val newBody = newRenaming(body)
      LetInEx(newBody, newDefs: _*)(letInEx.typeTag)

    // If it's not an operator, a let-in or a name we do nothing
    case ex => ex
  }

  /**
   * Calls rename, with the initial renaming map (= empty)
   */
  override def apply(ex: TlaEx): TlaEx = {
    preExistingNames ++= collectAllNames(ex)
    rename(alreadyRenamed = Map.empty)(ex)
  }

  // Counter maps used by normalization include only names that were not present in the input. This prevents an
  // unrelated '$' in a pre-existing name from being interpreted as a renaming counter.
  private def counterMapFromEx(takeMax: Boolean)(ex: TlaEx): counterMapType = ex match {
    case NameEx(name) if !preExistingNames.contains(name) =>
      parseName(name) match {
        case Some((base, ctr)) => Map(base -> ctr)
        case None              => Map.empty
      }

    case NameEx(_) => Map.empty

    case OperEx(_, args @ _*) =>
      args.map(counterMapFromEx(takeMax)).foldLeft(Map.empty[String, Int]) {
        mergeNameCounters(takeMax)
      }

    case LetInEx(body, defs @ _*) =>
      defs.map(counterMapFromDecl(takeMax)).foldLeft(counterMapFromEx(takeMax)(body)) {
        mergeNameCounters(takeMax)
      }

    case _ => Map.empty
  }

  private def counterMapFromDecl(takeMax: Boolean)(decl: TlaDecl): counterMapType = decl match {
    case TlaOperDecl(name, params, body) =>
      val names = name +: params.map(_.name)
      val nameAndParamMap =
        names.filterNot(preExistingNames.contains).flatMap(parseName).foldLeft(Map.empty[String, Int]) { (map, entry) =>
          mergeNameCounters(takeMax)(map, Map(entry))
        }
      mergeNameCounters(takeMax)(counterMapFromEx(takeMax)(body), nameAndParamMap)

    case _ => Map.empty
  }

  private def counterMapFromDecls(takeMax: Boolean)(decls: Iterable[TlaDecl]): counterMapType = {
    decls.map(counterMapFromDecl(takeMax)).foldLeft(Map.empty[String, Int]) {
      mergeNameCounters(takeMax)
    }
  }

  private def offsetInputName(offsets: counterMapType)(name: String): String = {
    if (preExistingNames.contains(name)) name else offsetName(offsets)(name)
  }

  /**
   * Reduces all variable counters by the amount specified in offsets.
   */
  private[lir] def shiftCounters(offsets: counterMapType): TlaExTransformation = tracker.trackEx {
    case ex @ NameEx(name) =>
      val newName = offsetInputName(offsets)(name)
      if (newName == name) ex
      else NameEx(newName)(ex.typeTag)

    case ex @ OperEx(op, args @ _*) =>
      val newArgs = args.map(shiftCounters(offsets))
      if (args == newArgs) ex
      else OperEx(op, newArgs: _*)(ex.typeTag)

    case ex @ LetInEx(body, defs @ _*) =>
      val offsetFn: String => String = offsetInputName(offsets)
      val self = shiftCounters(offsets)

      def xform: TlaOperDecl => TlaOperDecl =
        tracker.trackOperDecl { case d @ TlaOperDecl(n, params, b) =>
          // Copy preserves typeTag and .isRecursive
          d.copy(
              name = offsetFn(n),
              formalParams = params.map { case OperParam(p, a) =>
                OperParam(offsetFn(p), a)
              },
              body = self(b),
          )
        }

      val newDefs = defs.map(xform)
      val newBody = self(body)
      if (newBody == body && newDefs == defs) ex
      else LetInEx(newBody, newDefs: _*)(ex.typeTag)

    case ex => ex
  }

  // Lifted to decl
  private def shiftCountersD(offsets: counterMapType): TlaDeclTransformation = {
    tracker.fromExToDeclTransformation(shiftCounters(offsets))
  }

  // lifted to decls
  private def shiftCountersDs(offsets: counterMapType): Iterable[TlaDecl] => Iterable[TlaDecl] = {
    _.map(shiftCountersD(offsets))
  }

  /**
   * This method "normalizes" a previously renamed expression, so that the variable counter for each variable starts at
   * 1, if only variables appearing in `ex` are considered E.g. x5 + y3 > z4 becomes x1 + y1 > z1. Names registered by
   * `apply` or `syncFrom` are treated as pre-existing and preserved; only newly generated names are normalized.
   */
  def normalize(ex: TlaEx): TlaEx = {
    val offsetMap = counterMapFromEx(takeMax = false)(ex)
      .withFilter {
        _._2 > 1
      }
      .map { case (k, v) =>
        (k, v - 1)
      }
    shiftCounters(offsetMap)(ex)
  }

  def normalizeExs(exs: Iterable[TlaEx]): Iterable[TlaEx] = {
    val offsetMap = exs
      .map(
          counterMapFromEx(takeMax = false)
      )
      .foldLeft(Map.empty[String, Int]) {
        mergeNameCounters(takeMax = false)
      }
      .withFilter {
        _._2 > 1
      }
      .map { case (k, v) =>
        (k, v - 1)
      }

    exs.map {
      shiftCounters(offsetMap)
    }
  }

  // Lifted to decl
  def normalizeD: TlaDeclTransformation = {
    tracker.fromExToDeclTransformation(normalize)
  }

  // lifted to decls
  def normalizeDs(decls: Iterable[TlaDecl]): Iterable[TlaDecl] = {
    val offsetMap = counterMapFromDecls(takeMax = false)(decls)
      .withFilter {
        _._2 > 1
      }
      .map { case (k, v) =>
        (k, v - 1)
      }
    shiftCountersDs(offsetMap)(decls)
  }

  /**
   * Updates `nameCounters`, so that every for every entry a -> b, if makeName(a, c) appears in `ex`, it holds that c <=
   * b
   */
  def syncFrom(ex: TlaEx): Unit = {
    preExistingNames ++= collectAllNames(ex)
    val maxMap = nameCounterMapFromEx(takeMax = true)(ex)
    nameCounters = mergeNameCounters(takeMax = true)(nameCounters, maxMap)
  }

  // Lifted to decl
  private def syncFromD: TlaDecl => Unit = { decl =>
    decl match {
      case TlaOperDecl(name, params, body) =>
        preExistingNames ++= Set(name) ++ params.map(_.name)
        syncFrom(body)

      case _ =>
        preExistingNames += decl.name
    }
  }

  // Lifted to decls
  private def syncFromDs: Iterable[TlaDecl] => Unit = _.foreach(syncFromD)

  /**
   * Performs the following steps, in order:
   *   - Syncs from ex
   *   - Renames ex to ex'
   *   - Normalizes ex'
   */
  def syncAndNormalize(ex: TlaEx): TlaEx = {
    syncFrom(ex)
    normalize(apply(ex))
  }

  def syncAndNormalizeExs(exs: Iterable[TlaEx]): Iterable[TlaEx] = {
    exs.foreach(syncFrom)
    normalizeExs(exs.map {
      apply
    })
  }

  // Lifted to decl
  def syncAndNormalizeD(d: TlaDecl): TlaDecl = {
    syncFromD(d)
    normalizeD(tracker.fromExToDeclTransformation(this)(d))
  }

  // Lifted to decls
  def syncAndNormalizeDs(ds: Iterable[TlaDecl]): Iterable[TlaDecl] = {
    syncFromDs(ds)
    normalizeDs(ds.map(d => tracker.fromExToDeclTransformation(this)(d)))
  }

}
