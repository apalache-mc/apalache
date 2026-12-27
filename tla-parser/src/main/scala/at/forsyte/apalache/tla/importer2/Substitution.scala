package at.forsyte.apalache.tla.importer2

import at.forsyte.apalache.tla.lir.oper._
import com.typesafe.scalalogging.LazyLogging

/** The substitution of constants and variables by INSTANCE. */
object Substitution extends LazyLogging {
  // the operators that require special care under the substitutions by INSTANCE
  private val sensitiveOperators: Set[TlaOper] =
    Set(TlaActionOper.enabled, TlaActionOper.composition, TlaTempOper.leadsTo)

  /** Print a warning if we may translate the operator incorrectly when we substitute in its arguments. */
  def checkOperator(op: TlaOper): Unit =
    if (sensitiveOperators.contains(op)) {
      logger.warn(s"Substitution of ${op.name} needs care. The current implementation may fail to work.")
    }
}
