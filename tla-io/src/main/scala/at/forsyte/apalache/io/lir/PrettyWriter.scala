package at.forsyte.apalache.io.lir

import at.forsyte.apalache.io.PrettyPrinterError
import at.forsyte.apalache.tla.lir._
import at.forsyte.apalache.tla.lir.oper._
import at.forsyte.apalache.tla.lir.values._
import org.bitbucket.inkytonik.kiama.output.PrettyPrinter

import java.io.{File, FileWriter, PrintWriter, StringWriter}
import scala.collection.immutable.HashMap

/**
 * <p>A pretty printer to a file that formats a TLA+ expression to a given text width (normally, 80 characters). As
 * pretty-printing is hard, we are using the kiama library for finding an optimal layout. Note that this printer is not
 * using UTF8 characters, as its output should be readable by TLA+ Tools.</p>
 *
 * <p>Finding a nice code layout is hard. In many cases, it is also a matter of taste. To see the examples of
 * formatting, check TestPrettyWriter.</p>
 *
 * <p>TODO: Parameterize PrettyWriter by a Printer that would give us access to different graphical representations of
 * TLA+ expressions, e.g., UTFPrinter. </p>
 *
 * @param unflattened
 *   whether the modules are not flattened yet, see [[TlaInstanceDecl]]. In this case, all names are valid in TLA+, and
 *   we print them as they are, e.g., I!Op. We also keep the lists that have only one conjunction or disjunction. By
 *   default, a module is flat, so I!Op is the name of an operator in this module. Since we cannot define an operator of
 *   this name in TLA+, we print it as I_i_Op.
 *
 * @author
 *   Igor Konnov
 */
class PrettyWriter(
    writer: PrintWriter,
    layout: TextLayout = new TextLayout,
    declAnnotator: TlaDeclAnnotator = new TlaDeclAnnotator,
    unflattened: Boolean = false)
    extends PrettyPrinter with TlaWriter {
  override val defaultIndent: Int = layout.indent

  val REC_FUN_UNDEFINED = "recFunNameUndefined"
  // when printing a recursive function, this variable contains its name
  private var recFunName: String = REC_FUN_UNDEFINED

  private def prettyWriteDoc(doc: Doc): Unit = writer.write(pretty(doc, layout.textWidth).layout)

  def write(mod: TlaModule, extendedModuleNames: List[String] = List.empty): Unit =
    prettyWriteDoc(modToDoc(mod, extendedModuleNames))

  /**
   * Pretty-prints the given decl twice: Once as valid TLA, and once (before the TLA expression) in a comment, where
   * names of NameExs are replaced by their mapping in the nameReplacementMap. The output looks, for example, like this:
   *
   * {{{
   *  (* State0 ==
   *    ♢(x = 11) = FALSE
   * /\ ♢(x = 11)_unroll = FALSE *)
   * State0 ==
   *    __temporal_t_1 = FALSE
   * /\ __temporal_t_1_unroll = FALSE
   * }}}
   *
   * Here, the NameReplacementMap used was
   * {{{
   *  "__temporal_t_1" -> "♢(x = 11)",
   *  "__temporal_t_1_unroll" -> "♢(x = 11)_unroll"
   * }}}
   *
   * Here, the nameReplacementMap used was
   * {{{
   *  "__temporal_t_1" -> "♢(x = 11)",
   *  "__temporal_t_1_unroll" -> "♢(x = 11)_unroll"
   * }}}
   *
   * Note that the expression and its comment are the same, but the names for {{{__temporal_t_1}}} and
   * {{{__temporal_t_1_unroll}}} were substituted.
   * @see
   *   NameReplacementMap
   */
  def writeWithNameReplacementComment(decl: TlaDecl): Unit = {
    val declDoc = declToDoc(decl) <> line <> line
    if (NameReplacementMap.store.isEmpty) {
      prettyWriteDoc(declDoc)
    } else {
      val declComment = toCommentDoc(decl)
      prettyWriteDoc(declComment <> line <> declDoc)
    }
  }

  // Declarations have a trailing empty line
  def write(decl: TlaDecl): Unit = {
    prettyWriteDoc(declToDoc(decl) <> line <> line)
  }

  def write(expr: TlaEx): Unit = prettyWriteDoc(exToDoc((0, 0), expr, parseableName))

  def writeComment(commentStr: String): Unit = {
    prettyWriteDoc(wrapWithComment(commentStr) <> line)
  }

  def writeHeader(moduleName: String, extensionModuleNames: List[String] = List.empty): Unit =
    prettyWriteDoc(
        moduleNameDoc(moduleName) <> moduleExtendsDoc(extensionModuleNames) <> line
    )

  def writeFooter(): Unit = prettyWriteDoc(moduleTerminalDoc)

  private def moduleNameDoc(name: String): Doc = {
    val middle = s" MODULE ${parseableName(name)} "
    val nDashes = math.max(5, (layout.textWidth - middle.length) / 2) // int div rounds down
    s"${List.fill(nDashes)("-").mkString}$middle${List.fill(nDashes)("-").mkString}" <> line
  }

  private def moduleExtendsDoc(moduleNames: List[String]): Doc =
    if (moduleNames.isEmpty) emptyDoc
    else line <> text("EXTENDS") <> space <> hsep(moduleNames.map(n => text(parseableName(n))), comma) <> line

  private def moduleTerminalDoc: Doc =
    s"${List.fill(layout.textWidth)("=").mkString}" <> line

  def modToDoc(mod: TlaModule, extensionModuleNames: List[String] = List.empty): Doc = {
    moduleNameDoc(mod.name) <>
      moduleExtendsDoc(mod.extendsModules.toList ++ extensionModuleNames) <>
      lsep(declsToDocs(mod.declarations) :+ moduleTerminalDoc, line)
  }

  /**
   * Writes the provided expr as a doc. parentPrecedence determines whether and how to wrap expressions with braces.
   * nameResolver substitutes NameExs by the value that results from applying it to the name. If no substitution is
   * wanted, use (x: String) => x.
   */
  def exToDoc(
      parentPrecedence: (Int, Int),
      expr: TlaEx,
      nameResolver: String => String): Doc = {
    expr match {
      case NameEx(x) =>
        text(nameResolver(x))
      case ValEx(TlaStr(str))                => text(quoted(str))
      case ValEx(TlaInt(value)) if value < 0 =>
        wrapWithParen(parentPrecedence, TlaArithOper.uminus.precedence, text(value.toString))
      case ValEx(TlaInt(value))     => text(value.toString)
      case ValEx(TlaBool(b))        => text(if (b) "TRUE" else "FALSE")
      case ValEx(TlaBoolSet)        => text("BOOLEAN")
      case ValEx(TlaIntSet)         => text("Int")
      case ValEx(TlaNatSet)         => text("Nat")
      case ValEx(TlaRealSet)        => text("Real")
      case ValEx(TlaStrSet)         => text("STRING")
      case ValEx(TlaRealInfinity)   => text("Infinity")
      case ValEx(TlaDecimal(value)) => text(value.bigDecimal.toPlainString)

      case NullEx => text("\"NOP\"")

      case OperEx(op @ TlaActionOper.prime, e) =>
        val doc = exToDoc(op.precedence, e, nameResolver) <> "'"
        wrapWithParen(parentPrecedence, op.precedence, doc)

      case OperEx(TlaSetOper.enumSet) =>
        // an empty set
        text("{}")

      case OperEx(TlaSetOper.enumSet, arg) =>
        // a singleton set. We print {(x \in S)}, as {x \in S} looks like the beginning of {x \in S: P}.
        group("{" <> exToDoc(TlaSetOper.in.precedence, arg, nameResolver) <> "}")

      case OperEx(TlaSetOper.enumSet, args @ _*) =>
        // a set enumeration, e.g., { 1, 2, 3 }
        val argDocs = args.map(exToDoc((0, 0), _, nameResolver))
        val commaSeparated = folddoc(argDocs.toList, _ <> text(",") <@> _)
        group(braces(group(softline <> nest(commaSeparated, layout.indent)) <> softline))

      case OperEx(TlaFunOper.tuple, args @ _*) =>
        // a tuple, e.g., <<1, 2, 3>>
        val argDocs = args.map(exToDoc((0, 0), _, nameResolver))
        val commaSeparated = ssep(argDocs.toList, text(",") <> softline)
        group(text("<<") <> nest(linebreak <> commaSeparated, layout.indent) <> linebreak <> ">>")

      case Infix(sign, precedence, lhs, rhs) =>
        val lhsPrecedence = lhs match {
          // a + b + c is (a + b) + c, so (a + b) does not need parentheses
          case Infix(`sign`, _, _, _) if SymbolicOperators.leftAssociative.contains(sign) =>
            (precedence._1 - 1, precedence._2 - 1)

          case _ => precedence
        }
        val lhsDoc = exToDoc(lhsPrecedence, lhs, nameResolver)
        val doc = rhs match {
          case BulletedList(_) if parentPrecedence == (0, 0) =>
            // a =>
            //   /\ b
            //   /\ c
            //   /\ d
            lhsDoc <> space <> sign <> indented(rhs, nameResolver)

          case _ =>
            lhsDoc <> nest(line <> sign <> space <> exToDoc(precedence, rhs, nameResolver))
        }
        wrapWithParen(parentPrecedence, precedence, group(doc))

      case OperEx(op @ (TlaBoolOper.and | TlaBoolOper.or)) =>
        // an empty conjunction or disjunction
        text(if (op == TlaBoolOper.and) "TRUE" else "FALSE")

      case OperEx(TlaBoolOper.and | TlaBoolOper.or, arg) if !unflattened =>
        exToDoc(parentPrecedence, arg, nameResolver)

      case OperEx(op @ (TlaBoolOper.and | TlaBoolOper.or), args @ _*) =>
        val doc = nest(hardline <> listToDoc(op, args, nameResolver))
        if (parentPrecedence == (0, 0)) doc else parens(doc)

      case OperEx(op, x, set, pred)
          if op == TlaBoolOper.exists || op == TlaBoolOper.forall || op == TlaOper.chooseBounded =>
        val sign = PrettyWriter.bindingOps(op)
        val doc =
          group(
              group(text(sign) <> space <> exToDoc((0, 0), x, nameResolver) <> space <>
                text(PrettyWriter.binaryOps(TlaSetOper.in)) <> softline <>
                exToDoc(op.precedence, set, nameResolver) <> text(":")) <>
                indented(pred, nameResolver)
          ) ///

        wrapWithParen(parentPrecedence, op.precedence, doc)

      case OperEx(op, x, pred)
          if op == TlaBoolOper.existsUnbounded || op == TlaBoolOper.forallUnbounded ||
            op == TlaOper.chooseUnbounded =>
        val sign = PrettyWriter.bindingOps(op)
        val doc =
          group(
              group(text(sign) <> space <> exToDoc((0, 0), x, nameResolver) <> space <> text(":")) <>
                indented(pred, nameResolver)
          ) ///

        wrapWithParen(parentPrecedence, op.precedence, doc)

      case OperEx(op, x, pred) if op == TlaTempOper.EE || op == TlaTempOper.AA =>
        val sign = PrettyWriter.bindingOps(op)
        val doc =
          group(
              group(text(sign) <> space <> exToDoc((0, 0), x, nameResolver) <> ":") <>
                indented(pred, nameResolver)
          ) ///

        wrapWithParen(parentPrecedence, op.precedence, doc)

      case OperEx(TlaFunOper.rec, keysAndValues @ _*) =>
        // a record, e.g., [ x |-> 1, y |-> 2 ]
        val (ks, vs) = keysAndValues.zipWithIndex.partition(_._2 % 2 == 0)
        val (keys, values) = (ks.map(_._1), vs.map(_._1))
        // format each key-value pair (k, v) into k |-> v
        val boxes =
          keys
            .zip(values)
            .map(p => group(strNoQuotes(p._1) <> space <> "|->" <> indented(p._2, nameResolver))) ///

        group(brackets(nest(ssep(boxes.toList, comma <> line))))

      case OperEx(TlaSetOper.recSet, keysAndValues @ _*) =>
        // a record, e.g., [ x: S, y: T ]
        val (ks, vs) = keysAndValues.zipWithIndex.partition(_._2 % 2 == 0)
        val (keys, values) = (ks.map(_._1), vs.map(_._1))
        // format each key-value pair (k, v) into k: v
        val boxes =
          keys
            .zip(values)
            .map(p => group(strNoQuotes(p._1) <> ":" <> nest(line <> exToDoc((0, 0), p._2, nameResolver)))) ///

        group(brackets(nest(ssep(boxes.toList, comma <> line))))

      case OperEx(TlaFunOper.funDef, body, keysAndValues @ _*) =>
        val (ks, vs) = keysAndValues.zipWithIndex.partition(_._2 % 2 == 0)
        val (keys, values) = (ks.map(_._1), vs.map(_._1))
        // format each key-value pair (k, v) into k \in v
        val boxes =
          keys
            .zip(values)
            .map(p =>
              group(exToDoc((0, 0), p._1, nameResolver) <> space <> "\\in" <> nest(line <> exToDoc((0, 0), p._2,
                  nameResolver)))) ///

        val binders = ssep(boxes.toList, comma <> line)
        group(
            text("[") <>
              nest(line <> binders <> space <> "|->" <> indented(body, nameResolver)) <> line <>
              text("]")
        ) ////

      case OperEx(TlaSetOper.map, body, keysAndValues @ _*) =>
        val (ks, vs) = keysAndValues.zipWithIndex.partition(_._2 % 2 == 0)
        val (keys, values) = (ks.map(_._1), vs.map(_._1))
        // format each key-value pair (k, v) into k |-> v
        val boxes =
          keys
            .zip(values)
            .map(p =>
              group(exToDoc(TlaSetOper.in.precedence, p._1, nameResolver) <> space <>
                "\\in" <> nest(line <> exToDoc(TlaSetOper.in.precedence, p._2, nameResolver)))) ///

        val binders = ssep(boxes.toList, comma <> line)
        // SANY is confused about { x \in S: x \in T }, so print { (x \in S): x \in T }
        val bodyDoc = exToDoc(TlaSetOper.in.precedence, body, nameResolver)
        group(braces(nest(line <> bodyDoc <> text(":") <> nest(line <> binders)) <> line))

      case OperEx(TlaSetOper.filter, name, set, pred) =>
        val binding = group(
            exToDoc(TlaSetOper.in.precedence, name, nameResolver) <> softline <> "\\in" <>
              nest(line <> exToDoc(TlaSetOper.in.precedence, set, nameResolver))
        ) ///
        group(
            text("{") <> nest(line <> binding <> ":" <> indented(pred, nameResolver)) <> line <> text("}")
        ) ///

      case OperEx(TlaFunOper.app, funEx, argEx) =>
        val funDoc = exToDoc(TlaFunOper.app.precedence, funEx, nameResolver)
        group(funDoc <> accessorToDoc(argEx, nameResolver))

      case OperEx(TlaControlOper.ifThenElse, pred, thenEx, elseEx) =>
        val prec = TlaControlOper.ifThenElse.precedence
        val doc =
          group(
              text("IF") <> indented(pred, nameResolver, space) <> line <>
                text("THEN") <> indented(thenEx, nameResolver, space) <> line <>
                text("ELSE") <> indented(elseEx, nameResolver, space)
          ) ///

        wrapWithParen(parentPrecedence, prec, doc)

      case OperEx(TlaControlOper.caseWithOther, otherEx, guardsAndUpdates @ _*) =>
        // do not let the arms swallow the text after CASE, e.g., CASE p -> (IF a THEN b ELSE c) [] q -> d
        val prec = undelimitedInParens
        val (gs, us) = guardsAndUpdates.zipWithIndex.partition(_._2 % 2 == 0)
        val (guards, updates) = (gs.map(_._1), us.map(_._1))
        // format each guard-update pair (g, u) into ![g] = u
        val pairs =
          guards
            .zip(updates)
            .map(p =>
              group(exToDoc(prec, p._1, nameResolver) <>
                nest(line <> text("->") <> space <> exToDoc(prec, p._2, nameResolver)))) ///

        val pairsWithOther =
          if (otherEx == NullEx) {
            pairs
          } else {
            pairs :+ group("OTHER" <> nest(line <> "->" <> space <> exToDoc(prec, otherEx, nameResolver)))
          }

        val doc = group(text("CASE") <> nest(space <> folddoc(pairsWithOther.toList, _ <> line <> "[]" <> space <> _)))
        wrapWithParen(parentPrecedence, TlaControlOper.caseWithOther.precedence, doc)

      case opex @ OperEx(TlaControlOper.caseNoOther, guardsAndUpdates @ _*) =>
        // delegate this case to CASE with OTHER by passing NullEx
        exToDoc(parentPrecedence, OperEx(TlaControlOper.caseWithOther, NullEx +: guardsAndUpdates: _*)(opex.typeTag),
            nameResolver)

      case OperEx(TlaFunOper.except, funEx, keysAndValues @ _*) =>
        val (ks, vs) = TlaOper.deinterleave(keysAndValues)

        // the indices of nested functions, e.g., <<i, j>> for ![i][j]
        val indexDocs = ks.collect {
          case OperEx(TlaFunOper.tuple, indices @ _*) =>
            hcat(indices.map(accessorToDoc(_, nameResolver)))

          case _ =>
            throw new MalformedTlaError("Malformed expression", expr)
        }

        val valueDocs = vs.map(indented(_, nameResolver))

        // format each key-value pair (<<k>>, v) into ![k] = v
        val boxes =
          indexDocs
            .zip(valueDocs)
            .map { case (index, value) =>
              group(text("!") <> index <> space <> text("=") <> value)
            } ///

        val updates = ssep(boxes.toList, comma <> line)

        val doc =
          text("[") <> nest(line <> exToDoc(TlaFunOper.except.precedence, funEx, nameResolver) <>
            nest(softline <> text("EXCEPT") <> line <> updates)) <> line <>
            text("]")

        group(doc)

      // a set of functions [S -> T]
      case OperEx(TlaSetOper.funSet, domain, coDomain) =>
        // the precedence of \in, as [x \in S -> T] looks like the beginning of [x \in S |-> e]
        val doc =
          exToDoc(TlaSetOper.in.precedence, domain, nameResolver) <>
            nest(line <> text("->") <> space <> exToDoc((0, 0), coDomain, nameResolver))
        group(brackets(doc))

      // a labelled expression L3(a, b) :: 42
      case expr @ OperEx(oper @ TlaOper.label, decoratedExpr, ValEx(TlaStr(name)), args @ _*) =>
        val argDocs = args.map {
          case ValEx(TlaStr(str)) => text(str)
          case _                  => throw new MalformedTlaError("Malformed expression", expr)
        }
        val optionalArgs =
          if (args.isEmpty)
            emptyDoc
          else
            parens(ssep(argDocs.toList, text(",") <> softline))

        val doc =
          text(name) <> optionalArgs <> space <> "::" <>
            indented(decoratedExpr, nameResolver)
        // A label extends to the right, so treat it as undelimited when deciding whether its parent must group it.
        group(wrapWithParen(parentPrecedence, (0, 0), doc))

      // [A]_vars or <A>_vars
      case OperEx(op, action, vars) if op == TlaActionOper.stutter || op == TlaActionOper.nostutter =>
        val actionDoc = exToDoc((0, 0), action, nameResolver)
        val wrappedAction =
          if (op == TlaActionOper.stutter) brackets(actionDoc) else text("<<") <> actionDoc <> text(">>")
        group(wrappedAction <> "_" <> subscriptToDoc(vars, nameResolver))

      case OperEx(op, vars, action) if op == TlaTempOper.weakFairness || op == TlaTempOper.strongFairness =>
        val sign = if (op == TlaTempOper.weakFairness) "WF" else "SF"
        group(sign <> "_" <> subscriptToDoc(vars, nameResolver) <> parens(exToDoc((0, 0), action, nameResolver)))

      case OperEx(TlaFunOper.recFunRef) =>
        text(recFunName) // even if the name is undefined, print it

      // a unary operator that is mapped to Apalache IR
      case OperEx(op, arg) if PrettyWriter.unaryOps.contains(op) =>
        val argDoc = arg match {
          case OperEx(inner, _) if PrettyWriter.unaryOps.contains(inner) && op != TlaArithOper.uminus =>
            // there is only one way to read []~A
            exToDoc((0, 0), arg, nameResolver)

          case Infix(_, _, _, _) | OperEx(TlaSetOper.times, _*) =>
            // print ~(a = b), though TLA+ allows for ~a = b
            parens(exToDoc((0, 0), arg, nameResolver))

          case _ => exToDoc(op.precedence, arg, nameResolver)
        }
        val doc = text(PrettyWriter.unaryOps(op)) <> argDoc
        wrapWithParen(parentPrecedence, op.precedence, doc)

      case OperEx(TlaOper.apply, NameEx(name), arg) if SymbolicOperators.prefix.contains(name) =>
        val precedence = SymbolicOperators.prefix(name)
        // the operator -. is applied as -a
        val doc = name.stripSuffix(".") <> exToDoc(precedence, arg, nameResolver)
        wrapWithParen(parentPrecedence, precedence, doc)

      case OperEx(TlaOper.apply, NameEx(name), arg) if SymbolicOperators.postfix.contains(name) =>
        val precedence = SymbolicOperators.postfix(name)
        wrapWithParen(parentPrecedence, precedence, exToDoc(precedence, arg, nameResolver) <> name)

      // a n-ary operator that is mapped to Apalache IR
      case OperEx(op, args @ _*) if PrettyWriter.naryOps.contains(op) =>
        val sign = PrettyWriter.naryOps(op)
        val argDocs = args.map(exToDoc(op.precedence, _, nameResolver)).toList
        val doc = nest(folddoc(argDocs, _ <> line <> sign <> space <> _))
        wrapWithParen(parentPrecedence, op.precedence, group(doc))

      case OperEx(op @ TlaOper.apply, NameEx(name), args @ _*) =>
        val (decls, newArgs) = extractDecls(args)

        // apply an operator by its name, e.g., F(x)
        val application = parseableName(name) <> argsToDoc(newArgs, nameResolver)
        val doc = if (decls.isEmpty) group(application) else letToDocInParens(decls, application)

        wrapWithParen(parentPrecedence, op.precedence, doc)

      case OperEx(op @ TlaOper.apply, operEx, args @ _*) =>
        val operDoc = operEx match {
          case OperEx(TlaModuleOper.select, _*) => exToDoc((0, 0), operEx, nameResolver)
          // apply an operator by its definition, e.g., (LAMBDA x: x)(y)
          case _ => parens(exToDoc((0, 0), operEx, nameResolver))
        }
        wrapWithParen(parentPrecedence, op.precedence, group(operDoc <> argsToDoc(args, nameResolver)))

      // the operator of an instance, e.g., I(x)!Op
      case OperEx(op @ TlaModuleOper.select, instance, args @ _*) =>
        val instanceDoc = exToDoc((0, 0), instance, nameResolver) <> argsToDoc(args.init, nameResolver)
        wrapWithParen(parentPrecedence, op.precedence, instanceDoc <> "!" <> exToDoc((0, 0), args.last, nameResolver))

      case OperEx(TlaTheoremOper.assumeProve, args @ _*) =>
        val assumptions = args.init.map(exToDoc((0, 0), _, nameResolver)).toList
        group("ASSUME" <> nest(line <> ssep(assumptions, "," <> line)) <> line <>
          "PROVE" <> indented(args.last, nameResolver))

      // NEW x \in S in the assumptions of a theorem
      case OperEx(
              TlaTheoremOper.declare,
              ValEx(TlaStr(kind)),
              NameEx(name),
              ValEx(TlaInt(arity)),
              optionalSet @ _*,
          ) =>
        val kindDoc = if (kind == "CONSTANT") emptyDoc else text(kind) <> space
        val setDoc = optionalSet.map(set => space <> "\\in" <> space <> exToDoc((0, 0), set, nameResolver))
        "NEW" <> space <> kindDoc <> toDoc(OperParam(name, arity.toInt)) <> hcat(setDoc)

      case OperEx(op, args @ _*) =>
        val (decls, newArgs) = extractDecls(args)
        val argDocs = newArgs.map(exToDoc((0, 0), _, nameResolver)).toList
        val commaSeparated = ssep(argDocs, "," <> softline)
        // The standard operators may contain a '!' that refers to the standard module. Remove it.
        val lastIndexOfBang = op.name.lastIndexOf("!")
        val unqualifiedName = if (lastIndexOfBang < 0) op.name else (op.name.substring(lastIndexOfBang + 1))

        val doc =
          if (args.isEmpty) {
            text(unqualifiedName)
          } else if (decls.isEmpty) {
            group(unqualifiedName <> parens(commaSeparated))
          } else {
            letToDocInParens(decls, unqualifiedName <> parens(commaSeparated))
          }

        wrapWithParen(parentPrecedence, op.precedence, doc)

      case LetInEx(NameEx("LAMBDA"), TlaOperDecl("LAMBDA", params, body)) =>
        val paramsDoc = if (params.isEmpty) emptyDoc else space <> ssep(params.map(toDoc), "," <> softline)
        group("LAMBDA" <> paramsDoc <> ":" <> space <> exToDoc((0, 0), body, nameResolver))

      case LetInEx(body, decls @ _*) =>
        val declsDoc = declsToDocs(decls) match {
          case List(declDoc) if !decls.exists(_.isRecursive) => group("LET" <> space <> declDoc <> line <> "IN")
          case declDocs => "LET" <> nest(hardline <> ssep(declDocs, hardline)) <> hardline <> "IN"
        }
        val doc = group(declsDoc <> line <> exToDoc((0, 0), body, nameResolver))
        // Wrap in parens when nested inside another expression. In TLA+,
        // `LET c == f IN expr` scope extends as far right as possible, so
        // `f' = LET c == f IN [...] /\ g' = g` parses as
        // `f' = LET c == f IN ([...] /\ g' = g)`. Parens make the intended
        // grouping explicit.
        wrapWithParen(parentPrecedence, (0, 0), doc)

      case expr => throw new PrettyPrinterError(s"PrettyPrinter failed toDoc conversion on expression ${expr}")
    }
  }

  private def letToDocInParens(decls: List[Doc], application: Doc): Doc = {
    // Hoisting declarations turns an application into a LET whose scope extends to the right.
    // Always delimit it, even in contexts such as CASE OTHER that pass parent precedence (0, 0).
    parens(group(ssep(decls, line) <> line <> application))
  }

  /**
   * In TLA+, LET Op(x) == e IN Op cannot be an argument, as it is an operator, not an expression. This is a helper
   * function to extract the declarations so they can be printed before the operator application that would use them as
   * arguments.
   */
  def extractDecls(exprs: Seq[TlaEx]): (List[Doc], Seq[TlaEx]) = {
    val (decls, newArgs) = exprs.map {
      case expr @ LetInEx(_, TlaOperDecl("LAMBDA", _, _))                           => (Nil, expr)
      case LetInEx(body @ NameEx(name), decls @ _*) if decls.exists(_.name == name) => (decls, body)
      case expr                                                                     => (Nil, expr)
    }.unzip

    (decls.flatten.map(d => group("LET" <> space <> declToDoc(d) <> line <> "IN")).toList, newArgs)
  }

  /**
   * Pretty-writes the given decl, while replacing names with the values in the NameReplacementMap. Then, wrap the
   * result as a comment, since the substituted names might not be valid TLA.
   */
  def toCommentDoc(decl: TlaDecl): Doc = {
    wrapWithComment(declToDoc(decl,
            nameResolver = (x: String) => {
              NameReplacementMap.store.getOrElse(x, x)
            }))
  }

  def declToDoc(decl: TlaDecl, nameResolver: String => String = parseableName): Doc = decl match {
    case oper: TlaOperDecl if oper.isRecursive =>
      recursiveToDoc(oper) <> hardline <> definitionToDoc(oper, nameResolver)
    case _ => definitionToDoc(decl, nameResolver)
  }

  /**
   * Print the declarations of a module or LET-IN. In contrast to `declToDoc`, print RECURSIVE before the first use of
   * the operator. This use may precede the definition of the operator, if several operators call one another.
   */
  private def declsToDocs(decls: Seq[TlaDecl]): List[Doc] = {
    def uses(decl: TlaDecl, name: String): Boolean = decl match {
      case TlaOperDecl(_, _, body) => UsedNames(body).contains(name)
      case _                       => false
    }

    val recursive = decls.collect { case d: TlaOperDecl if d.isRecursive => d }
    val firstUses = recursive.groupBy(op => decls.find(d => d.eq(op) || uses(d, op.name)).map(_.ID))
    decls.toList.map { decl =>
      val headers = firstUses.getOrElse(Some(decl.ID), Seq.empty).map(recursiveToDoc(_) <> hardline)
      hcat(headers) <> definitionToDoc(decl, parseableName)
    }
  }

  private def recursiveToDoc(decl: TlaOperDecl): Doc =
    "RECURSIVE" <> space <> toDoc(OperParam(decl.name, decl.formalParams.length))

  private def definitionToDoc(decl: TlaDecl, nameResolver: String => String): Doc = {
    val annotations = declAnnotator(layout)(decl)

    // print the annotations in a comment above the declaration
    def withComment(doc: Doc): Doc =
      annotations.map(wrapWithComment(_) <> line <> doc).getOrElse(doc)

    // print `keyword name` or `keyword (* annotations *) name`
    def declareName(keyword: String, name: Doc): Doc =
      if (annotations.isEmpty) group(keyword <> space <> name) else keyword <> nest(line <> withComment(name))

    // print `keyword body` or `keyword name == body`
    def fact(keyword: String, definedName: Option[String], body: TlaEx): Doc = {
      val nameDoc = definedName.map(name => space <> parseableName(name) <> space <> "==").getOrElse(emptyDoc)
      withComment(group(keyword <> nameDoc <> indented(body, nameResolver)))
    }

    decl match {
      case decl @ TlaConstDecl(name) =>
        declareName("CONSTANT", toDoc(OperParam(name, decl.arity)))

      case TlaVarDecl(name) =>
        declareName("VARIABLE", parseableName(name))

      case TlaAssumeDecl(definedName, body) =>
        fact("ASSUME", definedName, body)

      case TlaTheoremDecl(definedName, body) =>
        fact("THEOREM", definedName, body)

      // a declaration of a recursive function
      case decl @ TlaOperDecl(name, List(), OperEx(TlaFunOper.recFunDef, body, keysAndValues @ _*)) =>
        val (ks, vs) = keysAndValues.zipWithIndex.partition(_._2 % 2 == 0)
        val (keys, values) = (ks.map(_._1), vs.map(_._1))
        // format each key-value pair (k, v) into k \in v
        val boxes =
          keys
            .zip(values)
            .map(p =>
              group(
                  exToDoc((0, 0), p._1, nameResolver)
                    <> space
                    <> "\\in"
                    <> nest(line <> exToDoc((0, 0), p._2, nameResolver))
              )) ///

        val binders = ssep(boxes.toList, comma <> line)

        // set the name of the recursive function. TLA+ forbids mutual recursion, so we do not need a stack
        recFunName = parseableName(name)
        // [x \in S]
        val binding = brackets(binders)
        // f[x \in S] == e
        val doc =
          localToDoc(decl.isLocal) <> parseableName(name) <> binding <> space <> "==" <> indented(body, nameResolver)
        recFunName = REC_FUN_UNDEFINED
        withComment(group(doc))

      case LetInstance(instance) if unflattened =>
        definitionToDoc(instance, nameResolver)

      case decl @ TlaOperDecl(name, params, body) =>
        val signature = localToDoc(decl.isLocal) <> signatureToDoc(name, params.map(toDoc))
        withComment(group(signature <> space <> "==" <> indented(body, nameResolver)))

      case TlaInstanceDecl(definedName, params, moduleName, substitutions, isLocal) =>
        val nameDoc = definedName.map(signatureToDoc(_, params.map(toDoc)) <> space <> "==" <> space)
        // omit x <- x, as it is implicit in TLA+
        val explicit = substitutions.filter {
          case (name, NameEx(other))                        => name != other
          case (name, OperEx(TlaOper.apply, NameEx(other))) => name != other
          case _                                            => true
        }
        val substDocs = explicit.map { case (name, ex) =>
          name <> space <> "<-" <> space <> exToDoc((0, 0), ex, nameResolver)
        }
        val withDoc =
          if (substDocs.isEmpty) emptyDoc
          else space <> "WITH" <> nest(line <> ssep(substDocs.toList, "," <> line))
        group(
            localToDoc(isLocal) <> hcat(nameDoc.toList) <> "INSTANCE" <> space <> parseableName(moduleName) <> withDoc)

      case TlaInnerModuleDecl(module) =>
        modToDoc(module)
    }
  }

  private def localToDoc(isLocal: Boolean): Doc = if (isLocal) "LOCAL" <> space else emptyDoc

  // Print A, A(x, y), x ++ y, etc.
  private def signatureToDoc(name: String, params: List[Doc]): Doc = params match {
    case Nil                                                      => parseableName(name)
    case List(lhs, rhs) if SymbolicOperators.infix.contains(name) => lhs <> space <> name <> space <> rhs
    case List(arg) if SymbolicOperators.prefix.contains(name)     => name <> space <> arg
    case List(arg) if SymbolicOperators.postfix.contains(name)    => arg <> space <> name
    case _ => parseableName(name) <> parens(ssep(params, "," <> softline))
  }

  // Print a parameter or a constant such as x, Op(_, _), _ ++ _.
  private def toDoc(param: OperParam): Doc =
    group(signatureToDoc(param.name, List.fill(param.arity)("_")))

  // Print the arguments of an operator: (x, y).
  private def argsToDoc(args: Seq[TlaEx], nameResolver: String => String): Doc = args match {
    case Seq() => emptyDoc
    // In contrast to `F( + )`, the text `F(+)` contains the operator `(+)`
    case Seq(NameEx(name)) if SymbolicOperators.contains(name) => parens(space <> name <> space)
    case _ => parens(ssep(args.map(exToDoc((0, 0), _, nameResolver)).toList, "," <> softline))
  }

  // Print what follows a function when it is applied to an argument or updated with EXCEPT: [i], [i, j], or .field
  private def accessorToDoc(arg: TlaEx, nameResolver: String => String): Doc = arg match {
    case ValEx(TlaStr(field)) if PrettyWriter.isFieldName(field) =>
      "." <> field

    case OperEx(TlaFunOper.tuple, indices @ _*) if indices.length > 1 =>
      val docs = indices.map(exToDoc((0, 0), _, nameResolver)).toList
      brackets(nest(linebreak <> ssep(docs, "," <> softline)) <> linebreak)

    case _ =>
      brackets(nest(linebreak <> exToDoc((0, 0), arg, nameResolver)) <> linebreak)
  }

  // Print an expression with additional indentation, separated from the previous text
  private def indented(ex: TlaEx, nameResolver: String => String, separator: Doc = line): Doc = ex match {
    case BulletedList(_)                                                     => exToDoc((0, 0), ex, nameResolver)
    case OperEx(op @ (TlaBoolOper.and | TlaBoolOper.or), arg) if unflattened =>
      nest(line <> listToDoc(op, Seq(arg), nameResolver))
    case _ => nest(separator <> exToDoc((0, 0), ex, nameResolver))
  }

  // Print a list of conjunctions or disjunctions. TLA+ recognizes a list by the alignment of its bullets. As the layout
  // library does not tell us the current column reliably, a list always starts on a new line.
  private def listToDoc(op: TlaOper, args: Seq[TlaEx], nameResolver: String => String): Doc = {
    val items = args.map { arg =>
      val argDoc = arg match {
        case BulletedList(innerOp) => listToDoc(innerOp, arg.asInstanceOf[OperEx].args, nameResolver)
        case _                     => exToDoc((0, 0), arg, nameResolver)
      }
      PrettyWriter.binaryOps(op) <> space <> nest(argDoc, 3)
    }
    ssep(items.toList, hardline)
  }

  // Match a conjunction or a disjunction that has to be printed as a list. TLA+ parses a /\ b /\ c as (a /\ b) /\ c.
  // Hence, we have to print a conjunction of three arguments like this:
  //
  // /\ a
  // /\ b
  // /\ c
  private object BulletedList {
    def unapply(ex: TlaEx): Option[TlaOper] = ex match {
      case OperEx(op @ (TlaBoolOper.and | TlaBoolOper.or), _, _, _, _*) => Some(op)
      case _                                                            => None
    }
  }

  // A line break that is always there, in contrast to `line`, which `group` turns into a space, if there is enough space
  // on the line. The trick is that this space is longer than any line.
  private val hardline: Doc = line(" " * (layout.textWidth + 1))

  // The precedence of a parent that puts expressions like LET-IN and IF-THEN-ELSE in parentheses, but not the other ones.
  private val undelimitedInParens: (Int, Int) = (1, 1)

  // Match the application of a binary operator that is written between its arguments: a + b.
  private object Infix {
    def unapply(ex: TlaEx): Option[(String, (Int, Int), TlaEx, TlaEx)] = ex match {
      case OperEx(TlaOper.apply, NameEx(name), lhs, rhs) =>
        // a user-defined operator such as a ++ b
        SymbolicOperators.infix.get(name).map((name, _, lhs, rhs))

      case OperEx(op, lhs, rhs) =>
        PrettyWriter.binaryOps.get(op).map((_, op.precedence, lhs, rhs))

      case _ => None
    }
  }

  private def wrapWithParen(parentPrecedence: (Int, Int), exprPrecedence: (Int, Int), doc: Doc): Doc = {
    // An expression has to be wrapped with parentheses if:
    //  1. The expression precedence is not entirely to the right of its parent's precedence, and
    //  2. The parent's precedence is not (0, 0). That is, (0, 0) consumes (0, 0).
    //  3. The expression does not have the highest precedence, as A(x), f[x], or {x} do. They have clear boundaries.
    if (!(exprPrecedence._1 > parentPrecedence._2) && parentPrecedence != (0, 0) && exprPrecedence._1 < 160) {
      // the expression precedence is not entirely to the right of its parent's precedence
      parens(doc)
    } else {
      doc // expression's precedence is higher, no need for parentheses
    }
  }

  private def subscriptToDoc(subscript: TlaEx, nameResolver: String => String): Doc = {
    val doc = exToDoc((0, 0), subscript, nameResolver)
    subscript match {
      case NameEx(_) | ValEx(TlaBool(_)) | OperEx(TlaOper.apply, NameEx(_)) | OperEx(TlaFunOper.tuple, _*) => doc
      case _ => parens(doc)
    }
  }

  private def wrapWithComment(comment: Doc): Doc = {
    text("(*") <> space <> comment <> space <> text("*)")
  }

  private def wrapWithComment(strings: List[String]): Doc = {
    text("(*") <> nest(lsep(strings.map(text), ""), defaultIndent) <> line <> text("*)")
  }

  private def strNoQuotes(ex: TlaEx): String = {
    ex match {
      case ValEx(TlaStr(s)) => s
      case _                => throw new IllegalStateException("Expected a string as a record key, found: " + ex)
    }
  }

  // A precompiled regex of patterns that are invalid in a TLA identifier
  // Matches:
  //
  // - `::`, Used by apalache for "namespacing" and module imports
  // - Anything that is not a TLA+2 "NameChar".
  //   https://github.com/tlaplus/rfcs/blob/2a772d9dd11acec5d7dedf30abfab91a49de48b8/language_standard/grammar/TLAPlus2Grammar.tla#L26
  //
  // We treat `::` special so that it will be replaced with a single `_`
  private val invalidIdentifierParts = """(::|[^a-zA-Z0-9_])""".r

  // In our tests, TLC will only accept identifiers that start with a prefix
  // matching this pattern, even tho the spec of the grammar says numerals should
  // also be valid following an underscore.
  // https://github.com/tlaplus/rfcs/blob/2a772d9dd11acec5d7dedf30abfab91a49de48b8/language_standard/grammar/TLAPlus2Grammar.tla#L26
  private val validIdentifierPrefix = """_*[a-zA-Z]""".r

  // Sanitize an identifier to ensure it can be read by TLC
  private def sanitizeID(s: String): String = {
    if (PrettyWriter.reservedWords.contains(s)) {
      s + "_"
    } else {
      val s0 = if (validIdentifierPrefix.findPrefixOf(s).isDefined) s else "id" + s
      invalidIdentifierParts.replaceAllIn(s0, "_")
    }
  }

  private def parseableName(name: String): String = {
    if (unflattened || SymbolicOperators.contains(name)) {
      name
    } else {
      // An operator name may contain '!' if it comes from an instance. Replace '!' with "_i_".
      // Additionally, the name may contain '$', which is produced during preprocessing. Replace '$' with "_si_".
      sanitizeID(name.replaceAll("!", "_i_").replaceAll("\\$", "_si_"))
    }
  }

  // Print a string literal
  private def quoted(str: String): String = {
    val escaped = str.flatMap {
      case '\\' => "\\\\"
      case '"'  => "\\\""
      case '\n' => "\\n"
      case '\t' => "\\t"
      case '\r' => "\\r"
      case '\f' => "\\f"
      case c    => c.toString
    }
    "\"" + escaped + "\""
  }

  def close(): Unit = writer.close()
}

object PrettyWriter {

  /**
   * Write a module to a file (without appending).
   *
   * @param module
   *   a TLA module
   * @param outputFile
   *   an output file that will be created or overwritten
   */
  def write(module: TlaModule, outputFile: File): Unit = {
    val writer = new PrintWriter(new FileWriter(outputFile, false))
    try {
      new PrettyWriter(writer).write(module)
    } finally {
      writer.close()
    }
  }

  def writeAsString(module: TlaModule, extendedModules: List[String] = TlaWriter.STANDARD_MODULES): String = {
    val buf = new StringWriter()
    val prettyWriter = new PrettyWriter(new PrintWriter(buf))
    prettyWriter.write(module, extendedModules)
    buf.toString()
  }

  // the words that cannot be used as identifiers, see Section 15.1.1 of Specifying Systems
  private val reservedWords: Set[String] =
    ("ACTION ASSUME ASSUMPTION AXIOM BY CASE CHOOSE CONSTANT CONSTANTS COROLLARY DEF DEFINE DEFS DOMAIN " +
      "ELSE ENABLED EXCEPT EXTENDS HAVE HIDE IF IN INSTANCE LAMBDA LEMMA LET LOCAL MODULE NEW OBVIOUS " +
      "OMITTED ONLY OTHER PICK PROOF PROPOSITION PROVE QED RECURSIVE SF_ STATE SUBSET SUFFICES TAKE " +
      "TEMPORAL THEN THEOREM UNCHANGED UNION USE VARIABLE VARIABLES WF_ WITH WITNESS").split(" ").toSet

  // Can we write r.field instead of r["field"]?
  private def isFieldName(field: String): Boolean =
    field.matches("_*[a-zA-Z][a-zA-Z0-9_]*") && !reservedWords.contains(field) && !field.matches("(WF|SF)_.*")

  protected val unaryOps = HashMap(
      TlaBoolOper.not -> "~",
      TlaArithOper.uminus -> "-",
      TlaSetOper.union -> "UNION ",
      TlaSetOper.powerset -> "SUBSET ",
      TlaActionOper.enabled -> "ENABLED ",
      TlaActionOper.unchanged -> "UNCHANGED ",
      TlaFunOper.domain -> "DOMAIN ",
      TlaTempOper.box -> "[]",
      TlaTempOper.diamond -> "<>",
  ) ////

  protected val binaryOps =
    HashMap(
        TlaOper.eq -> "=",
        TlaOper.ne -> "/=",
        TlaBoolOper.and -> "/\\",
        TlaBoolOper.or -> "\\/",
        TlaBoolOper.implies -> "=>",
        TlaBoolOper.equiv -> "<=>",
        TlaArithOper.plus -> "+",
        TlaArithOper.minus -> "-",
        TlaArithOper.mult -> "*",
        TlaArithOper.div -> "\\div",
        TlaArithOper.mod -> "%",
        TlaArithOper.realDiv -> "/",
        TlaArithOper.exp -> "^",
        TlaArithOper.dotdot -> "..",
        TlaArithOper.lt -> "<",
        TlaArithOper.gt -> ">",
        TlaArithOper.le -> "<=",
        TlaArithOper.ge -> ">=",
        TlaSetOper.in -> "\\in",
        TlaSetOper.notin -> "\\notin",
        TlaSetOper.cap -> "\\intersect",
        TlaSetOper.cup -> "\\union",
        TlaSetOper.setminus -> "\\",
        TlaSetOper.subseteq -> "\\subseteq",
        TlaActionOper.composition -> "\\cdot",
        TlaTempOper.leadsTo -> "~>",
        TlaTempOper.guarantees -> "-+->",
        TlaSeqOper.concat -> "\\o",
        ApalacheOper.assign -> ":=",
    ) ////

  protected val naryOps: Map[TlaOper, String] = HashMap(
      TlaSetOper.times -> "\\X"
  ) ////

  protected val bindingOps = HashMap(
      TlaBoolOper.exists -> "\\E",
      TlaBoolOper.forall -> "\\A",
      TlaOper.chooseBounded -> "CHOOSE",
      TlaBoolOper.existsUnbounded -> "\\E",
      TlaBoolOper.forallUnbounded -> "\\A",
      TlaOper.chooseUnbounded -> "CHOOSE",
      TlaTempOper.EE -> "\\EE",
      TlaTempOper.AA -> "\\AA",
  ) ////
}
