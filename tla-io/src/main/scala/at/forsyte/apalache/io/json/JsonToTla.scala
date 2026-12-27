package at.forsyte.apalache.io.json

import at.forsyte.apalache.tla.lir.src.SourceStore
import at.forsyte.apalache.tla.lir._
import at.forsyte.apalache.tla.lir.src.{SourceLocation, SourcePosition, SourceRegion}
import at.forsyte.apalache.tla.lir.values._
import convenience.tla
import UntypedPredefs._
import at.forsyte.apalache.io.lir.TypeTagReader
import scala.util.Try
import scala.util.Success
import scala.util.Failure

/**
 * A semi-abstraction of a json decoder. It is independent of the concrete JsonRepresentation, resp.
 * ScalaFromJsonAdapter implementation. Inverse to TlaToJson, i.e. as{X}( TlaToJson( a : X) ) == a, where X =
 * TlaEx/TlaDecl/TlaModule
 *
 * @tparam T
 *   Any class extending JsonRepresentation
 */
class JsonToTla[T <: JsonRepresentation](
    scalaAdapter: ScalaFromJsonAdapter[T],
    sourceStoreOpt: Option[SourceStore] = None,
  )(implicit typeTagReader: TypeTagReader)
    extends JsonDecoder[T] {

  private def missingField(fieldName: String): JsonDeserializationError =
    new JsonDeserializationError(s"JSON has no field named [$fieldName].")

  private def getOrThrow(json: T, fieldName: String): T =
    json.getFieldOpt(fieldName).getOrElse { throw missingField(fieldName) }

  private def asFParam(json: T): OperParam = {
    val kindField = getOrThrow(json, TlaToJson.kindFieldName)
    val kind = scalaAdapter.asStr(kindField)

    kind match {
      case "OperParam" =>
        val nameField = getOrThrow(json, "name")
        val name = scalaAdapter.asStr(nameField)
        val arityField = getOrThrow(json, "arity")
        val arity = scalaAdapter.asInt(arityField)
        OperParam(name, arity)
      case _ => throw new JsonDeserializationError(s"$kind is not a valid OperParam kind")
    }
  }

  private def asTlaVal(json: T): TlaValue = {
    val kindField = getOrThrow(json, TlaToJson.kindFieldName)
    val kind = scalaAdapter.asStr(kindField)

    kind match {
      case "TlaStr" =>
        val valField = getOrThrow(json, "value")
        val valStr = scalaAdapter.asStr(valField)
        TlaStr(valStr)
      case "TlaDecimal" =>
        val valField = getOrThrow(json, "value")
        val valStr = scalaAdapter.asStr(valField)
        val dec = BigDecimal(valStr)
        TlaDecimal(dec)
      case "TlaInt" =>
        val valField = getOrThrow(json, "value")
        val bi = valField
          .getFieldOpt("bigInt")
          .map { biField =>
            BigInt(scalaAdapter.asStr(biField))
          }
          .getOrElse {
            BigInt(scalaAdapter.asInt(valField))
          }
        TlaInt(bi)
      case "TlaBool" =>
        val valField = getOrThrow(json, "value")
        val valBool = scalaAdapter.asBool(valField)
        TlaBool(valBool)
      case "TlaBoolSet"      => TlaBoolSet
      case "TlaIntSet"       => TlaIntSet
      case "TlaStrSet"       => TlaStrSet
      case "TlaNatSet"       => TlaNatSet
      case "TlaRealSet"      => TlaRealSet
      case "TlaRealInfinity" => TlaRealInfinity
      case _                 => throw new JsonDeserializationError(s"$kind is not a valid TlaValue kind")
    }
  }

  def getSourceLocationOpt(json: T): Option[SourceLocation] = for {
    sourceObj <- json.getFieldOpt(TlaToJson.sourceFieldName)
    fileName <- sourceObj.getFieldOpt("filename").map(scalaAdapter.asStr)
    fromObj <- sourceObj.getFieldOpt("from")
    toObj <- sourceObj.getFieldOpt("to")
    fromLine <- fromObj.getFieldOpt("line").map(scalaAdapter.asInt)
    fromCol <- fromObj.getFieldOpt("column").map(scalaAdapter.asInt)
    toLine <- toObj.getFieldOpt("line").map(scalaAdapter.asInt)
    toCol <- toObj.getFieldOpt("column").map(scalaAdapter.asInt)
  } yield SourceLocation(
      fileName,
      SourceRegion(
          SourcePosition(fromLine, fromCol),
          SourcePosition(toLine, toCol),
      ),
  )

  def setLoc(identifiable: Identifiable, locationOpt: Option[SourceLocation]): Unit =
    sourceStoreOpt.foreach { store =>
      locationOpt.foreach { loc =>
        store.add(identifiable.ID, loc)
      }
    }

  override def asTlaModule(moduleJson: T): TlaModule = {
    val kindField = getOrThrow(moduleJson, TlaToJson.kindFieldName)
    val kind = scalaAdapter.asStr(kindField)
    if (kind != "TlaModule")
      throw new JsonDeserializationError(s"JSON kind is $kind, expected TlaModule")

    val nameField = getOrThrow(moduleJson, "name")
    val name = scalaAdapter.asStr(nameField)
    val declField = getOrThrow(moduleJson, "declarations")
    val declObjSeq = scalaAdapter.asSeq(declField)
    val decls = declObjSeq.map(asTlaDecl)

    val extendsModules = moduleJson.getFieldOpt("extends").toSeq.flatMap(scalaAdapter.asSeq).map(scalaAdapter.asStr)
    TlaModule(name, decls, extendsModules)
  }

  override def asTlaDecl(declJson: T): TlaDecl = {
    val typeField = getOrThrow(declJson, TlaToJson.typeFieldName)
    val tag = scalaAdapter.asStr(typeField)
    val typeTag = typeTagReader(tag)
    val kindField = getOrThrow(declJson, TlaToJson.kindFieldName)
    val kind = scalaAdapter.asStr(kindField)
    val decl = kind match {
      case "TlaTheoremDecl" =>
        val definedName = declJson.getFieldOpt("name").map(scalaAdapter.asStr)
        val bodyField = getOrThrow(declJson, "body")
        val body = asTlaEx(bodyField)
        TlaTheoremDecl(definedName, body)(typeTag)
      case "TlaVarDecl" =>
        val nameField = getOrThrow(declJson, "name")
        val name = scalaAdapter.asStr(nameField)
        TlaVarDecl(name)(typeTag)
      case "TlaConstDecl" =>
        val nameField = getOrThrow(declJson, "name")
        val name = scalaAdapter.asStr(nameField)
        val constDecl = TlaConstDecl(name)(typeTag)
        constDecl.arity = declJson.getFieldOpt("arity").map(scalaAdapter.asInt).getOrElse(0)
        constDecl
      case "TlaOperDecl" =>
        val nameField = getOrThrow(declJson, "name")
        val name = scalaAdapter.asStr(nameField)
        val recField = getOrThrow(declJson, "isRecursive")
        val isRecursive = scalaAdapter.asBool(recField)
        val bodyField = getOrThrow(declJson, "body")
        val body = asTlaEx(bodyField)
        val paramsField = getOrThrow(declJson, "formalParams")
        val paramsObjList = scalaAdapter.asSeq(paramsField).toList
        val fParams = paramsObjList.map(asFParam)
        val opDecl = TlaOperDecl(name, fParams, body)(typeTag)
        opDecl.isRecursive = isRecursive
        opDecl.isLocal = declJson.getFieldOpt("isLocal").exists(scalaAdapter.asBool)
        opDecl

      case "TlaAssumeDecl" =>
        val definedName = declJson.getFieldOpt("name").map(scalaAdapter.asStr)
        val bodyField = getOrThrow(declJson, "body")
        val body = asTlaEx(bodyField)
        TlaAssumeDecl(definedName, body)(typeTag)

      case "TlaInstanceDecl" =>
        val definedName = declJson.getFieldOpt("name").map(scalaAdapter.asStr)
        val moduleName = scalaAdapter.asStr(getOrThrow(declJson, "module"))
        val params = scalaAdapter.asSeq(getOrThrow(declJson, "formalParams")).toList.map(asFParam)
        val substitutions = scalaAdapter.asSeq(getOrThrow(declJson, "substitutions")).map { subst =>
          scalaAdapter.asStr(getOrThrow(subst, "name")) -> asTlaEx(getOrThrow(subst, "value"))
        }
        val isLocal = scalaAdapter.asBool(getOrThrow(declJson, "isLocal"))
        TlaInstanceDecl(definedName, params, moduleName, substitutions, isLocal)(typeTag)

      case "TlaInnerModuleDecl" =>
        TlaInnerModuleDecl(asTlaModule(getOrThrow(declJson, "module")))(typeTag)

      case _ => throw new JsonDeserializationError(s"$kind is not a valid TlaDecl kind")
    }
    setLoc(decl, getSourceLocationOpt(declJson))
    decl
  }

  override def asTlaEx(exJson: T): TlaEx = {
    val kindField = getOrThrow(exJson, TlaToJson.kindFieldName)
    val kind = scalaAdapter.asStr(kindField)
    if (kind == "NullEx") NullEx // TODO: We really shouldn't support NullEx long-term
    val typeField = getOrThrow(exJson, TlaToJson.typeFieldName)
    val tag = scalaAdapter.asStr(typeField)
    val typeTag = typeTagReader(tag)
    val ex = kind match {
      case "NameEx" =>
        val nameField = getOrThrow(exJson, "name")
        val name = scalaAdapter.asStr(nameField)
        NameEx(name)(typeTag)
      case "ValEx" =>
        val valueField = getOrThrow(exJson, "value")
        val value = asTlaVal(valueField)
        ValEx(value)(typeTag)
      case "OperEx" =>
        val operField = getOrThrow(exJson, "oper")
        val operString = scalaAdapter.asStr(operField)
        val argsField = getOrThrow(exJson, "args")
        val argsObjSeq = scalaAdapter.asSeq(argsField)
        // TODO: Implement a oper.name -> oper mapping and avoid Builder hackery
        val args = argsObjSeq.map(asTlaEx).map { BuilderTlaExWrapper }
        tla.byName(operString, args: _*).withTag(typeTag)
      case "LetInEx" =>
        val bodyField = getOrThrow(exJson, "body")
        val body = asTlaEx(bodyField)
        val declsField = getOrThrow(exJson, "decls")
        val declsObjSeq = scalaAdapter.asSeq(declsField)
        val decls = declsObjSeq.map(asTlaDecl)
        assert(decls.forall { _.isInstanceOf[TlaOperDecl] })
        val operDecls = decls.map { _.asInstanceOf[TlaOperDecl] }
        LetInEx(body, operDecls: _*)(typeTag)
      case _ => throw new JsonDeserializationError(s"$kind is not a valid TlaEx kind")
    }
    setLoc(ex, getSourceLocationOpt(exJson))
    ex
  }

  override def fromRoot(rootJson: T): Seq[TlaModule] = {
    val versionField = getOrThrow(rootJson, TlaToJson.versionFieldName)
    val version = scalaAdapter.asStr(versionField)
    val current = JsonVersion.current
    if (version != current) {
      throw new JsonDeserializationError(s"JSON version is $version, expected $current.")
    } else {
      val modulesField = getOrThrow(rootJson, "modules")
      scalaAdapter.asSeq(modulesField).map(asTlaModule)
    }
  }

  override def fromSingleModule(json: T): Try[TlaModule] = for {
    modules <- Try(fromRoot(json))
    module <- modules match {
      case m +: Nil => Success(m)
      case _        => Failure(new JsonDeserializationError(s"JSON included more than one module"))
    }
  } yield module
}
