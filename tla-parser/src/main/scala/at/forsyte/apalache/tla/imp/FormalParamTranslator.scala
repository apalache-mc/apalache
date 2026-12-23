package at.forsyte.apalache.tla.imp

import at.forsyte.apalache.tla.lir.OperParam
import tla2sany.semantic.FormalParamNode

/**
 * A translator of FormalParamNode.
 *
 * @author
 *   konnov
 */
class FormalParamTranslator(context: Context) {
  def translate(param: FormalParamNode): OperParam = {
    OperParam(context.symbolName(param).intern(), param.getArity)
  }
}

object FormalParamTranslator {
  def apply(context: Context): FormalParamTranslator = {
    new FormalParamTranslator(context)
  }

  // Placeholder declarations are translated before operator bodies and do not yet have a binding context.
  def apply(): FormalParamTranslator = {
    new FormalParamTranslator(Context())
  }
}
