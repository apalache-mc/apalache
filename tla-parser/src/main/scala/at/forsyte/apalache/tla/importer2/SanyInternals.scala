package at.forsyte.apalache.tla.importer2

import tla2sany.semantic._
import tla2sany.st.{SyntaxTreeConstants, TreeNode}

/**
 * Access to the data that SANY has, but does not expose in the interface of its semantic nodes.
 */
object SanyInternals {

  /** The pairs of `x` and `e` in INSTANCE M WITH x <- e. See https://github.com/tlaplus/tlaplus/issues/1565. */
  def substitutions(node: InstanceNode): Seq[Subst] = readField[Array[Subst]](node, "substs").toSeq

  /** The parameters `x` and `y` of a label `lab(x, y) :: e`. */
  def parameters(node: LabelNode): Seq[FormalParamNode] = readField[Array[FormalParamNode]](node, "params").toSeq

  /** The modules that are listed in EXTENDS, in the order of their appearance. */
  def extendedModules(node: ModuleNode): Seq[String] =
    node.getTreeNode.heirs()(1).heirs().toSeq.drop(1).map(_.getImage).filter(_ != ",")

  /**
   * SANY joins the arguments of instances with the arguments of an operator. That is, `I(x)!J!Op(y)` is an application
   * of the operator `I!J!Op` to `x` and `y`. This method finds the instances and the number of their arguments in the
   * syntax tree, that is, `(I, 1), (J, 0)` for our example.
   */
  def instances(node: OpApplNode): Seq[(String, Int)] = {
    val callee = node.getTreeNode match {
      case application if application.isKind(SyntaxTreeConstants.N_OpApplication) => application.heirs()(0)
      case name                                                                   => name
    }
    val prefixes = childrenOfKind(callee, SyntaxTreeConstants.N_IdPrefix)
    prefixes.flatMap(childrenOfKind(_, SyntaxTreeConstants.N_IdPrefixElement)).map { element =>
      // the arguments are given as: ( x , y )
      val nargs = childrenOfKind(element, SyntaxTreeConstants.N_OpArgs).map(_.heirs().length / 2).sum
      (element.heirs()(0).getImage, nargs)
    }
  }

  private def childrenOfKind(node: TreeNode, kind: Int): Seq[TreeNode] =
    Option(node.heirs()).toSeq.flatten.filter(_.isKind(kind))

  private def readField[T](node: SemanticNode, name: String): T = {
    val field = node.getClass.getDeclaredField(name)
    field.setAccessible(true)
    field.get(node).asInstanceOf[T]
  }
}
