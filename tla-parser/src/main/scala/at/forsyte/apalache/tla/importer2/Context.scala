package at.forsyte.apalache.tla.importer2

import at.forsyte.apalache.tla.lir.UntypedPredefs._
import at.forsyte.apalache.tla.lir._
import at.forsyte.apalache.tla.lir.oper.TlaOper

/** What a name stands for; see [[Context.find]]. */
sealed trait Meaning

/** A declaration, an operator parameter, or a bound variable that has the given name in the flat module. */
case class FlatName(name: String) extends Meaning

/** An operator that is built in the IR, e.g., `Append` of the module `Sequences`. */
case class BuiltinOperator(op: TlaOper) extends Meaning

/** The function `f` inside its definition `f[x \in S] == e`. */
case object RecursiveFunction extends Meaning

/** An expression that replaces the name, e.g., `e` in INSTANCE M WITH x <- e. It is written in the given context. */
case class Closure(ex: TlaEx, context: Context) extends Meaning

/** An operator whose definition is written in the given context. */
case class Operator(decl: TlaOperDecl, context: Context) extends Meaning {

  /** Two operators are the same if they refer to the same definition through the same instances. */
  def id: (UID, List[UID]) = (decl.ID, context.instanceIds)
}

/**
 * An instance `I(p) == INSTANCE M WITH x <- e` that is written in the given context, which knows the meaning of `p`.
 */
case class Instance(decl: TlaInstanceDecl, context: Context) extends Meaning {
  def withArguments(args: Seq[Meaning]): Instance =
    copy(context = context.add(decl.formalParams.map(_.name).zip(args)))

  /** The arguments of this instance and its enclosing instances, ordered from outermost to innermost. */
  def arguments: Seq[Meaning] = context.instanceArguments ++ decl.formalParams.map(p => context.locals(p.name))

  /** The context inside the instantiated module. */
  def inside: Context = Context(context.module, Some(this)).in(context.module.findModule(decl.moduleName))
}

/**
 * The context in which an expression is written. It specifies what the names mean.
 *
 * @param module
 *   the module that contains the expression
 * @param instance
 *   the instance through which we view the module, if present
 * @param locals
 *   the meaning of operator parameters, bound variables, `@`, and the names that are defined in LET-IN
 */
case class Context(module: SymbolTable, instance: Option[Instance] = None, locals: Map[String, Meaning] = Map.empty) {
  def add(names: Iterable[(String, Meaning)]): Context = copy(locals = locals ++ names)

  /** Find the meaning of a name. If the name belongs to an instance, e.g., `I!Op`, the instance has no parameters. */
  def find(name: String): Option[Meaning] =
    name.indexOf('!', 1) match {
      case -1 =>
        locals
          .get(name)
          .orElse(module.findSymbol(name).map(meaningOf))
          .orElse(Builtins.findOperator(name).map(BuiltinOperator))

      case index =>
        find(name.take(index)).collect { case i: Instance => i.inside }.flatMap(_.find(name.drop(index + 1)))
    }

  /** The meaning of a symbol that is visible in the module. */
  def meaningOf(symbol: Symbol): Meaning = {
    val outer = symbol.via.foldLeft(this) { case (context, via) => Instance(via.instance, context.in(via.home)).inside }
    val context = outer.in(symbol.home)
    val moduleName = symbol.home.module.name
    symbol.decl match {
      case _: TlaConstDecl | _: TlaVarDecl => context.findReplacement(symbol.name).getOrElse(FlatName(symbol.name))
      case TlaAssumeDecl(_, body)          => Closure(body, context)
      case TlaTheoremDecl(_, body)         => Closure(body, context)
      case instance: TlaInstanceDecl       => Instance(instance, context)
      case operator: TlaOperDecl           =>
        Builtins
          .findOperator(moduleName, operator.name)
          .map(BuiltinOperator)
          .orElse(Builtins.findValue(moduleName, operator.name).map(v => Closure(ValEx(v), context)))
          .getOrElse(Operator(operator, context))
    }
  }

  def instanceArguments: Seq[Meaning] = instance.toSeq.flatMap(_.arguments)

  def instanceIds: List[UID] = instance.toList.flatMap(i => i.decl.ID :: i.context.instanceIds)

  /**
   * Look at another module through the same instance. If the instance does not replace anything in this module, drop
   * the instance context. For example, an operator of `Utils` denotes the same operator in every module that has
   * `INSTANCE Utils` when `Utils` has no constants or variables.
   */
  def in(other: SymbolTable): Context = instance match {
    case Some(Instance(decl, outer)) if decl.formalParams.isEmpty && !decl.substitutions.exists { case (x, _) =>
          other.replaceableNames(x)
        } =>
      outer.in(other)

    case _ => Context(other, instance)
  }

  // find the expression that replaces a constant or a variable
  private def findReplacement(name: String): Option[Meaning] = instance.flatMap { case Instance(decl, outer) =>
    // if the instance does not replace the name, it belongs to a module around the instantiated module
    decl.substitutions.collectFirst { case (`name`, ex) => Closure(ex, outer) }.orElse(outer.findReplacement(name))
  }
}
