package at.forsyte.apalache.tla.passes.assignments

import at.forsyte.apalache.infra.passes.DerivedPredicates
import at.forsyte.apalache.infra.passes.Pass.PassResult
import at.forsyte.apalache.io.lir.TlaWriterFactory
import at.forsyte.apalache.tla.lir._
import at.forsyte.apalache.tla.lir.storage.BodyMapFactory
import at.forsyte.apalache.tla.lir.transformations.{decorateWithPrime, TransformationTracker}
import at.forsyte.apalache.tla.lir.transformations.standard._
import at.forsyte.apalache.tla.types.tla
import com.google.inject.Inject
import com.typesafe.scalalogging.LazyLogging

/**
 * PrimingPass adds primes to the variables in state initializers and constant initializers.
 */
class PrimingPassImpl @Inject() (
    derivedPreds: DerivedPredicates,
    tracker: TransformationTracker,
    writerFactory: TlaWriterFactory)
    extends PrimingPass with LazyLogging {

  override def name: String = "PrimingPass"

  override def execute(tlaModule: TlaModule): PassResult = {
    val declarations = tlaModule.declarations
    val varSet = tlaModule.varDeclarations.map(_.name).toSet
    val constSet = tlaModule.constDeclarations.map(_.name).toSet
    val deepCopy = DeepCopy(tracker)

    val bodyMap = BodyMapFactory.makeFromDecls(declarations)

    def prime(name: String, names: Set[String]): TlaOperDecl = {
      val decl = bodyMap(name)
      val primedName = name + "Primed"
      logger.info(s"  > Introducing $primedName for $name'")
      val newBody = decorateWithPrime(names, tracker)(deepCopy.deepCopyEx(decl.body))
      // Safe constructor: cannot be recursive
      tracker.holdOperDecl(decl, tla.decl(primedName, tla.unchecked(newBody)))
    }

    val cinitPrimed = derivedPreds.cinit.map(prime(_, constSet))
    val newDeclarations = declarations ++ cinitPrimed :+ prime(derivedPreds.init, varSet)
    val newModule = tlaModule.copy(declarations = newDeclarations)

    writeOut(writerFactory, newModule)

    Right(newModule)
  }

  override def dependencies = Set(ModuleProperty.Configured)

  override def transformations = Set(ModuleProperty.Primed)
}
