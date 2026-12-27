package at.forsyte.apalache.tla.importer2

import org.w3c.dom.{Element, Node}
import tla2sany.semantic.ModuleNode
import tla2sany.xml.SymbolContext

import javax.xml.parsers.DocumentBuilderFactory

/**
 * Compare modules by their meaning, as SANY sees it. We use the XML exporter of SANY, which resolves all names. Its
 * output is independent of our IR. Hence, the comparison finds a mistake even if we make it both in the importer and in
 * the printer.
 *
 * We ignore locations, comments, and proofs. The following expressions are different in SANY but equal in our IR, so we
 * convert the left ones to the right ones:
 *
 *   - `\E x, y \in S: P` and `\E x \in S: \E y \in S: P`,
 *   - a list of two conjunctions and `A /\ B`,
 *   - `f[x \in S] == e` and `f == [x \in S |-> e]`,
 *   - `r["f"]` and `r.f`,
 *   - the name of a subexpression, e.g., `A!2`, and the subexpression itself.
 */
object SanyXml {

  /** The normalized module as an indented text, which is convenient for finding differences. */
  def apply(module: ModuleNode): Seq[String] = {
    val document = DocumentBuilderFactory.newInstance().newDocumentBuilder().newDocument()
    val context = new SymbolContext()
    module.export(document, context)
    val entries =
      elements(context.getContextElement(document)).map(entry => textOf(entry, "UID") -> elements(entry).last)
    val name = module.getName.toString
    val lines = new SanyXml(name, entries.toMap).lines(entries.collectFirst {
      case (_, e) if e.getTagName == "ModuleNode" && textOf(e, "uniquename") == name => e
    }.get)
    // the exporter does not go into inner modules
    lines ++ module.getInnerModules.toSeq.flatMap(apply)
  }

  private case class Tree(label: String, children: Seq[Tree]) {
    def lines(indent: String = ""): Seq[String] = (indent + label) +: children.flatMap(_.lines(indent + " "))
  }

  private val ignored =
    Set(
        "location",
        "level",
        "pre-comments",
        "proof",
        "by",
        "steps",
        "omitted",
        "obvious",
        "UseOrHideNode",
        "leibniz",
    )

  private def elements(node: Node): Seq[Element] = {
    val children = node.getChildNodes
    (0 until children.getLength).map(children.item).collect { case e: Element => e }
  }

  private def child(element: Element, tag: String): Option[Element] = elements(element).find(_.getTagName == tag)

  private def textOf(element: Element, tag: String): String =
    child(element, tag).map(_.getTextContent.trim).getOrElse("")
}

private class SanyXml(moduleName: String, entries: Map[String, Element]) {
  import SanyXml._

  // The symbols that are bound inside a definition: parameters, variables, and the operators of LET-IN. We refer to them
  // by their nesting levels. The other symbols are visible in the whole module, so we refer to them by their names.
  private type Env = Map[String, Tree]

  def lines(module: Element): Seq[String] = {
    val symbols = elements(module).map {
      case ref if ref.getTagName.endsWith("Ref") && fileOf(ref) == moduleName => convert(entryOf(ref), Map.empty)
      case e                                                                  => convert(e, Map.empty)
    }
    Tree("module", symbols.flatten).lines()
  }

  private def uidOf(ref: Element): String = textOf(ref, "UID")

  private def entryOf(ref: Element): Element = entries(uidOf(ref))

  private def fileOf(ref: Element): String =
    child(entryOf(ref), "location").map(textOf(_, "filename")).getOrElse("")

  private def isRef(e: Element): Boolean = e.getTagName.endsWith("Ref")

  private def bind(refs: Seq[Element], env: Env): Env =
    refs.foldLeft(env) { (e, ref) => e + (uidOf(ref) -> Tree(s"#${e.size}", Nil)) }

  private def convert(e: Element, env: Env): Seq[Tree] = e.getTagName match {
    case tag if ignored.contains(tag) => Nil

    case _ if isRef(e) =>
      val symbol = Tree(textOf(entryOf(e), "uniquename") + "@" + fileOf(e), Nil)
      Seq(env.getOrElse(uidOf(e), symbol))

    case "OpApplNode" =>
      Seq(convertApplication(e, env))

    case "LetInNode" =>
      val refs = elements(child(e, "opDefs").get)
      val inner = bind(refs, env)
      Seq(Tree("LET",
              refs.flatMap(ref => convert(entryOf(ref), inner)) ++ child(e, "body").toSeq.flatMap(convert(_, inner))))

    case "FormalParamNode" =>
      Seq(Tree(textOf(e, "uniquename") + "/" + textOf(e, "arity"), Nil))

    case tag =>
      // the elements with parameters are operators, instances, and theorems
      val params = child(e, "params").toSeq.filter(_ => tag != "LabelNode").flatMap(elements).flatMap {
        case ref if isRef(ref) => Seq(ref)
        case leibniz           => elements(leibniz).filter(isRef)
      }
      val inner = bind(params, env)
      val declared = params.flatMap(ref => convert(entryOf(ref), env))
      val children =
        elements(e).filterNot(c => c.getTagName == "params" && tag != "LabelNode").flatMap(convert(_, inner))
      val text = if (elements(e).isEmpty) Seq(Tree("'" + e.getTextContent + "'", Nil)) else Nil
      Seq(Tree(tag, declared ++ children ++ text))
  }

  private def convertApplication(e: Element, env: Env): Tree = {
    val operatorRef = elements(child(e, "operator").get).head
    val operands = elements(child(e, "operands").get)
    val isBuiltin = entryOf(operatorRef).getTagName == "BuiltInKind"
    val name = if (isBuiltin) textOf(entryOf(operatorRef), "uniquename") else ""
    val canonicalName = (name, operands) match {
      case ("$ConjList", Seq(_, _))                                 => "\\land"
      case ("$DisjList", Seq(_, _))                                 => "\\lor"
      case ("$FcnApply", Seq(_, e)) if e.getTagName == "StringNode" => "$RcdSelect"
      case ("$NonRecursiveFcnSpec", _)                              => "$FcnConstructor"
      case _                                                        => name
    }

    child(e, "boundSymbols").map(elements) match {
      case None if name == "$Nop" =>
        convert(operands.head, env).head

      case None =>
        val operator = if (isBuiltin) Seq(Tree(canonicalName, Nil)) else convert(operatorRef, env)
        Tree("apply", operator ++ operands.flatMap(convert(_, env)))

      case Some(bounds) =>
        val patterns = bounds.flatMap { bound =>
          val (refs, others) = elements(bound).partition(ref => ref.getTagName == "FormalParamNodeRef")
          val (tuple, set) = others.partition(_.getTagName == "tuple")
          // x, y \in S is the same as x \in S, y \in S
          if (tuple.nonEmpty) Seq((refs, set)) else refs.map(ref => (Seq(ref), set))
        }
        val isComprehension = Set("$FcnConstructor", "$RecursiveFcnSpec", "$SetOfAll").contains(canonicalName)
        convertBinder(canonicalName, if (isComprehension) Seq(patterns) else patterns.map(Seq(_)), operands, env)
    }
  }

  // Convert \E x \in S, y \in T: P to \E x \in S: \E y \in T: P. The patterns inside one group are bound simultaneously.
  private def convertBinder(
      name: String,
      groups: Seq[Seq[(Seq[Element], Seq[Element])]],
      operands: Seq[Element],
      env: Env): Tree = {
    val variables = groups.head.flatMap { case (refs, set) =>
      Tree("bind", refs.flatMap(ref => convert(entryOf(ref), env)) ++ set.flatMap(convert(_, env))) :: Nil
    }
    val inner = bind(groups.head.flatMap(_._1), env)
    val body =
      if (groups.length > 1) Seq(convertBinder(name, groups.tail, operands, inner))
      else operands.flatMap(convert(_, inner))
    Tree(name, variables ++ body)
  }
}
