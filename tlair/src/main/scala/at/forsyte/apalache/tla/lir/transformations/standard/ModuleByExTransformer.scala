package at.forsyte.apalache.tla.lir.transformations.standard

import at.forsyte.apalache.tla.lir._
import at.forsyte.apalache.tla.lir.transformations.impl.IdleTracker
import at.forsyte.apalache.tla.lir.transformations.{TlaExTransformation, TlaModuleTransformation, TransformationTracker}

/**
 * This transformer uses a TlaExTransformer to modify the bodies of operator declarations inside a module.
 *
 * @author
 *   Igor Konnov
 */
class ModuleByExTransformer(
                             tracker: TransformationTracker,
    exTrans: TlaExTransformation,
                             applyTo: TlaDecl => Boolean)
    extends TlaModuleTransformation {

  def this(exTrans: TlaExTransformation, applyTo: TlaDecl => Boolean = _ => true) =
    this(new IdleTracker, exTrans, applyTo)

  override def apply(mod: TlaModule): TlaModule = {
    val mapOneDeclaration = tracker.trackDecl {
      case d @ TlaOperDecl(_, _, body) =>
        val newBody = exTrans(body)
        if (newBody.ID == d.body.ID) {
          d
        } else {
          d.copy(body = newBody)
        }

      case d @ TlaAssumeDecl(definedName, body) =>
        val newBody = exTrans(body)
        if (newBody.ID == body.ID) {
          d
        } else {
          TlaAssumeDecl(definedName, newBody)(d.typeTag)
        }

      case d => d
    }

    def mapIfIncluded(decl: TlaDecl): TlaDecl = {
      if (applyTo(decl)) {
        mapOneDeclaration(decl)
      } else {
        decl
      }
    }

    new TlaModule(mod.name, mod.declarations.map(mapIfIncluded))
  }
}

object ModuleByExTransformer {
  def apply(
             tracker: TransformationTracker,
             exTrans: TlaExTransformation,
             include: TlaDecl => Boolean = _ => true): ModuleByExTransformer =
    new ModuleByExTransformer(tracker, exTrans, include)

  def apply(exTrans: TlaExTransformation): ModuleByExTransformer = {
    new ModuleByExTransformer(exTrans)
  }

  def apply(
      exTrans: TlaExTransformation,
      include: TlaDecl => Boolean): ModuleByExTransformer = {
    new ModuleByExTransformer(exTrans, include)
  }
}
