package at.forsyte.apalache.tla.importer2

import at.forsyte.apalache.tla.imp.{OpApplTranslator, StandardLibrary}
import at.forsyte.apalache.tla.lir.TlaValue
import at.forsyte.apalache.tla.lir.oper.TlaOper
import at.forsyte.apalache.tla.lir.values._
import tla2sany.semantic.{ASTConstants, OpDefNode}

/**
 * The values and operators that are built in the IR. Some of them are built in TLA+, e.g., `TRUE` and `=`, whereas the
 * other ones are defined in the standard modules, e.g., `Int` and `Append`.
 */
object Builtins {
  private val builtinValues: Map[String, TlaValue] = Map(
      "FALSE" -> TlaBool(false),
      "TRUE" -> TlaBool(true),
      "BOOLEAN" -> TlaBoolSet,
      "STRING" -> TlaStrSet,
  )

  /** Match an operator, no matter whether it comes from EXTENDS or INSTANCE. */
  object Operator {
    def unapply(node: OpDefNode): Option[TlaOper] =
      if (node.getKind == ASTConstants.BuiltInKind) findOperator(node.getName.toString)
      else findOperator(moduleOf(node), node.getSource.getName.toString)
  }

  /** Match a value, no matter whether it comes from EXTENDS or INSTANCE. */
  object Value {
    def unapply(node: OpDefNode): Option[TlaValue] =
      if (node.getKind == ASTConstants.BuiltInKind) builtinValues.get(node.getName.toString)
      else findValue(moduleOf(node), node.getSource.getName.toString)
  }

  /** Find an operator that does not belong to any module, e.g., `=`. */
  def findOperator(name: String): Option[TlaOper] = OpApplTranslator.simpleOpcodeToTlaOper.get(name)

  /** Find an operator by the name of the module that defines it, and by its name in this module. */
  def findOperator(module: String, name: String): Option[TlaOper] =
    StandardLibrary.libraryOperators.get((module, name)).orElse(StandardLibrary.globalOperators.get(name))

  /** Find a value by the name of the module that defines it, and by its name in this module. */
  def findValue(module: String, name: String): Option[TlaValue] = StandardLibrary.libraryValues.get((module, name))

  // the module that originally defines the operator
  private def moduleOf(node: OpDefNode): String = node.getSource.getOriginallyDefinedInModuleNode.getName.toString
}
