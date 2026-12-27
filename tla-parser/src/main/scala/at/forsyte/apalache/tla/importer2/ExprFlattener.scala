package at.forsyte.apalache.tla.importer2

import at.forsyte.apalache.tla.imp.SanyImporterException
import at.forsyte.apalache.tla.lir.UntypedPredefs._
import at.forsyte.apalache.tla.lir._
import at.forsyte.apalache.tla.lir.oper._
import at.forsyte.apalache.tla.lir.transformations.TransformationTracker
import at.forsyte.apalache.tla.lir.transformations.standard.DeclarationSorter

import com.typesafe.scalalogging.LazyLogging

import scala.annotation.tailrec

/**
 * Translate expressions of unflattened modules into expressions of the flat module.
 *
 * Every expression is written in a [[Context]], which tells us what the names mean. For example, if the root module has
 * `I == INSTANCE M WITH x <- y + 1`, then `x` in the operators of `M` stands for the expression `y + 1` in the context
 * of the root module. The translation uses a [[Scope]] to track the operator names available in the flat module. If an
 * operator has no name there, e.g., a LOCAL operator of `M`, we define it with LET-IN where it is used.
 *
 * @param context
 *   what the names mean in the original expression
 * @param scope
 *   which names are available in the flat module
 * @param tracker
 *   a tracker of the changes
 *
 * @author
 *   Igor Konnov
 */
class ExprFlattener(context: Context, scope: Scope, tracker: TransformationTracker) extends LazyLogging {
  import ExprFlattener._

  /** The same flattener for the expressions that are written in another context. */
  def in(newContext: Context): ExprFlattener = new ExprFlattener(newContext, scope, tracker)

  private def in(newScope: Scope): ExprFlattener = new ExprFlattener(context, newScope, tracker)

  def flatten(original: TlaEx): TlaEx = tracker.trackEx {
    // every expression needs its own identifier, even if we flatten the same operator several times
    case ValEx(value) => ValEx(value)

    case ex @ (NameEx(_) | OperEx(TlaModuleOper.select, _*)) => refer(find(ex))

    case OperEx(TlaOper.apply, operator, args @ _*) => applyOperator(find(operator), args.map(flatten))

    case LetInEx(body, LetInstance(instance)) if instance.definedName.isEmpty =>
      // For I!A(x)!2, the expression refers to the parameters of A, which are defined around LET-IN
      val inside = Instance(instance, context).inside
      val params = context.locals.filterNot { case (name, _) => inside.module.findSymbol(name).nonEmpty }
      in(inside.add(params)).flatten(body)

    case LetInEx(body, decls @ _*) => flattenLetIn(body, decls)

    case OperEx(op, x, set, body) if quantifiers.contains(op) =>
      val inner = bind(namesOf(x))
      OperEx(op, inner.flatten(x), flatten(set), inner.flatten(body))

    case OperEx(op, x, body) if unboundedQuantifiers.contains(op) =>
      val inner = bind(namesOf(x))
      OperEx(op, inner.flatten(x), inner.flatten(body))

    case OperEx(op, body, variablesAndSets @ _*) if comprehensions.contains(op) =>
      val pairs = variablesAndSets.grouped(2).toSeq
      val inner = bind(pairs.flatMap(pair => namesOf(pair.head)))
      val flatPairs = pairs.flatMap { case Seq(x, set) => Seq(inner.flatten(x), flatten(set)) }
      OperEx(op, inner.flatten(body) +: flatPairs: _*)

    case OperEx(TlaFunOper.except, function, updates @ _*) =>
      val flatUpdates = updates.grouped(2).toSeq.zipWithIndex.flatMap { case (Seq(path, value), i) =>
        val previous = previousValue(function, updates.take(2 * i), path)
        Seq(flatten(path), in(context.add(Seq("@" -> previous))).flatten(value))
      }
      OperEx(TlaFunOper.except, flatten(function) +: flatUpdates: _*)

    case OperEx(TlaOper.label, body, name, _*) =>
      // the parameters of a label matter only for the names of subexpressions, which SANY has already resolved
      OperEx(TlaOper.label, flatten(body), flatten(name))

    case OperEx(TlaTheoremOper.assumeProve, _*) =>
      throw new SanyImporterException("Expected an expression, found ASSUME-PROVE")

    case OperEx(op, args @ _*) =>
      if (context.instance.nonEmpty && substitutionSensitiveOperators.contains(op)) {
        logger.warn(s"Substitution of ${op.name} needs care. The current implementation may fail to work.")
      }
      OperEx(op, args.map(flatten): _*)

    case ex => ex
  }(original)

  /**
   * Flatten the operators of the module, including the operators of its instances such as `I!Op`.
   *
   * @return
   *   the flattener for the expressions that can refer to these operators, and the flat operators
   */
  def defineOperators(symbols: Iterable[Symbol]): (ExprFlattener, Seq[TlaOperDecl]) =
    defineWithFreshNames(_.collectDefinitions(symbols))

  // Collect definitions, give them names that are not in use, and flatten them
  private def defineWithFreshNames(collect: ExprFlattener => Seq[Definition]): (ExprFlattener, Seq[TlaOperDecl]) = {
    // collect the operator names first, as the parameters of instances should not clash with them
    val (newScope, names) = scope.addNames(collect(this).map(_.name))
    val inner = in(newScope)
    inner.define(collect(inner).zip(names).map { case (definition, name) => definition.copy(name = name) })
  }

  private def collectDefinitions(
      symbols: Iterable[Symbol],
      prefix: String = "",
      instanceParams: Seq[OperParam] = Seq()): Seq[Definition] =
    symbols.toSeq.flatMap { symbol =>
      context.meaningOf(symbol) match {
        case operator: Operator => Seq(Definition(prefix + symbol.name, operator, instanceParams))
        case instance: Instance => collectFromInstance(instance, prefix + symbol.name, instanceParams)
        case _                  => Seq()
      }
    }

  private def collectFromInstance(
      instance: Instance,
      name: String,
      outerParams: Seq[OperParam] = Seq()): Seq[Definition] = {
    val (newScope, names) = scope.addNames(instance.decl.formalParams.map(_.name))
    val params = instance.decl.formalParams.zip(names).map { case (param, name) => param.copy(name = name) }
    val inside = instance.withArguments(names.map(FlatName)).inside
    in(newScope).in(inside).collectDefinitions(inside.module.exported, name + "!", outerParams ++ params)
  }

  // Flatten the operators that may refer to one another. Their names are already in the scope.
  private def define(definitions: Seq[Definition]): (ExprFlattener, Seq[TlaOperDecl]) = {
    val inner = in(scope.addDefinitions(definitions))
    (inner, definitions.map(inner.flattenDefinition))
  }

  private def flattenDefinition(definition: Definition): TlaOperDecl = {
    val Operator(original, home) = definition.operator
    val self = original.body match {
      case OperEx(TlaFunOper.recFunDef, _*) => Seq(original.name -> RecursiveFunction)
      case _                                => Seq()
    }
    val withInstanceParams = in(scope.copy(names = scope.names ++ definition.instanceParams.map(_.name)))
    val (inner, names) = withInstanceParams.in(home.add(self)).bindWithNames(original.formalParams.map(_.name))
    val params = original.formalParams.zip(names).map { case (param, name) => param.copy(name = name) }
    val decl = TlaOperDecl(definition.name, definition.instanceParams.toList ++ params, inner.flatten(original.body))
    decl.isRecursive = original.isRecursive
    tracker.holdOperDecl(original, decl)
  }

  private def flattenLetIn(body: TlaEx, decls: Seq[TlaOperDecl]): TlaEx = {
    val (operators, instances) = decls.partitionMap {
      case LetInstance(instance) => Right(instance)
      case operator              => Left(operator)
    }
    val (withNames, names) = bindWithNames(operators.map(_.name))
    // an instance may refer to the operators and to the instances before it
    val (last, instantiated) = instances.foldLeft((withNames, Seq.empty[TlaOperDecl])) {
      case ((flattener, flattened), instance) =>
        val (next, newDecls) = flattener.defineLetInstance(instance)
        (next, flattened ++ newDecls)
    }
    val flatOperators = last.flattenLetOperators(operators.zip(names))
    val flatBody = last.flatten(body)
    val sorted = DeclarationSorter.instance(TlaModule("LET", removeUnused(flatBody, flatOperators, instantiated)))
    if (sorted.declarations.isEmpty) flatBody else LetInEx(flatBody, sorted.operDeclarations: _*)
  }

  // An instance has all operators of its module. Keep only those that are used, directly or indirectly.
  @tailrec
  private def removeUnused(
      body: TlaEx,
      used: Seq[TlaOperDecl],
      instantiated: Seq[TlaOperDecl]): Seq[TlaOperDecl] = {
    val names = UsedNames(body) ++ used.flatMap(UsedNames(_))
    val (newlyUsed, others) = instantiated.partition(d => names(d.name))
    if (newlyUsed.isEmpty) used else removeUnused(body, used ++ newlyUsed, others)
  }

  private def flattenLetOperators(operators: Seq[(TlaOperDecl, String)]): Seq[TlaOperDecl] =
    operators.map { case (decl, name) => flattenDefinition(Definition(name, Operator(decl, context))) }

  private def defineLetInstance(decl: TlaInstanceDecl): (ExprFlattener, Seq[TlaOperDecl]) = {
    val instance = Instance(decl, context)
    in(context.add(Seq(decl.name -> instance)))
      .defineWithFreshNames(_.collectFromInstance(instance, decl.name))
  }

  // Find what an operator name stands for. In I(x)!Op, the arguments of the instance are given explicitly.
  private def find(ex: TlaEx): Meaning = {
    val meaning = ex match {
      case NameEx(name) => context.find(name)

      case OperEx(TlaModuleOper.select, instance, args @ _*) =>
        val NameEx(member) = args.last
        Some(find(instance))
          .collect { case i: Instance =>
            i.withArguments(args.init.map(Closure(_, context))).inside
          }
          .flatMap(_.find(member))

      case _ => None
    }
    meaning.getOrElse(throw new SanyImporterException(s"Unknown name in module ${context.module.module.name}: $ex"))
  }

  // Refer to a declaration, a parameter, or an operator, e.g., when it is passed as an argument
  private def refer(meaning: Meaning): TlaEx = meaning match {
    case FlatName(name)      => NameEx(name)
    case RecursiveFunction   => OperEx(TlaFunOper.recFunRef)
    case Closure(ex, home)   => in(home).flatten(ex)
    case BuiltinOperator(op) => wrapWithLetIn(op)
    case operator: Operator  =>
      scope.definitions.get(operator.id) match {
        case Some(definition) if definition.instanceParams.isEmpty =>
          NameEx(definition.name)

        case _ =>
          // The operator has no name in the flat module, e.g., it is a LOCAL operator of another module.
          val (newScope, names) = scope.addNames(Seq(operator.decl.name))
          val (_, decls) = in(newScope).define(Seq(Definition(names.head, operator)))
          LetInEx(NameEx(names.head), decls: _*)
      }

    case Instance(decl, _) =>
      throw new SanyImporterException(s"Unexpected reference to the instance ${decl.name}")
  }

  // Apply an operator to the arguments that are already flattened
  private def applyOperator(meaning: Meaning, args: Seq[TlaEx]): TlaEx = meaning match {
    case BuiltinOperator(op) => OperEx(op, args: _*)

    case Closure(name: NameEx, home) => in(home).applyOperator(in(home).find(name), args)

    case operator: Operator if scope.definitions.contains(operator.id) =>
      val definition = scope.definitions(operator.id)
      val instanceArgs = operator.context.instanceArguments.takeRight(definition.instanceParams.length).map(refer)
      OperEx(TlaOper.apply, (NameEx(definition.name) +: instanceArgs) ++ args: _*)

    case _ =>
      refer(meaning) match {
        case LetInEx(name, decls @ _*) => LetInEx(OperEx(TlaOper.apply, name +: args: _*), decls: _*)
        case name                      => OperEx(TlaOper.apply, name +: args: _*)
      }
  }

  // Wrap a built-in operator so it can be passed as an argument. For example, `+` becomes:
  // LET __PLUS_123(__p120, __p121) == __p120 + __p121 IN __PLUS_123
  private def wrapWithLetIn(op: TlaOper): TlaEx = {
    val nparams = op.arity match {
      case FixedArity(n) => n
      case _             =>
        throw new SanyImporterException("Expected an operator with a fixed number of arguments, found: " + op.name)
    }
    val params = List.fill(nparams)("__p" + UID.unique)
    val name = s"__${op.name}_${UID.unique}"
    LetInEx(NameEx(name), TlaOperDecl(name, params.map(OperParam(_, 0)), OperEx(op, params.map(NameEx(_)): _*)))
  }

  // What `@` means in the last update of [f EXCEPT ![i] = e, ![j][k] = @ + 1]. Updates are applied sequentially, so
  // `@` denotes [f EXCEPT ![i] = e][j][k]. See p. 304 of Specifying Systems.
  private def previousValue(function: TlaEx, earlierUpdates: Seq[TlaEx], path: TlaEx): Meaning = {
    val earlierPaths = earlierUpdates.grouped(2).map(_.head)
    // the common case is a record: in [r EXCEPT !.a = e, !.b = @ + 1], the first update does not change r.b
    val updated =
      if (earlierPaths.forall(areDisjoint(_, path))) function
      else OperEx(TlaFunOper.except, function +: earlierUpdates: _*)
    Closure(indicesOf(path).foldLeft(updated)(OperEx(TlaFunOper.app, _, _)), context)
  }

  // introduce bound variables, operator parameters, or the names of LET-IN operators
  private def bind(names: Seq[String]): ExprFlattener = bindWithNames(names)._1

  private def bindWithNames(names: Seq[String]): (ExprFlattener, Seq[String]) = {
    val (newScope, newNames) = scope.addNames(names)
    (in(context.add(names.zip(newNames.map(FlatName)))).in(newScope), newNames)
  }
}

object ExprFlattener {
  // e.g., \E x \in S: P and \E <<x, y>> \in S: P
  private val quantifiers: Set[TlaOper] =
    Set(TlaBoolOper.exists, TlaBoolOper.forall, TlaOper.chooseBounded, TlaSetOper.filter)

  // e.g., \E x: P
  private val unboundedQuantifiers: Set[TlaOper] = Set(
      TlaBoolOper.existsUnbounded,
      TlaBoolOper.forallUnbounded,
      TlaOper.chooseUnbounded,
      TlaTempOper.EE,
      TlaTempOper.AA,
  )

  // e.g., { e: x \in S, y \in T }
  private val comprehensions: Set[TlaOper] = Set(TlaSetOper.map, TlaFunOper.funDef, TlaFunOper.recFunDef)

  // the operators that require special care under the substitutions by INSTANCE
  private val substitutionSensitiveOperators: Set[TlaOper] =
    Set(TlaActionOper.enabled, TlaActionOper.composition, TlaTempOper.leadsTo)

  // the indices i and j in [f EXCEPT ![i][j] = e]
  private def indicesOf(path: TlaEx): Seq[TlaEx] = path match {
    case OperEx(TlaFunOper.tuple, indices @ _*) => indices
    case ex => throw new SanyImporterException("Unexpected index expression in EXCEPT: " + ex)
  }

  // Whether two paths in EXCEPT always lead to different locations, as in ![i].a and ![j].b
  private def areDisjoint(left: TlaEx, right: TlaEx): Boolean = indicesOf(left).zip(indicesOf(right)).exists {
    case (ValEx(l), ValEx(r)) => l != r
    case _                    => false
  }

  // the names in a variable or in a tuple of variables
  private def namesOf(pattern: TlaEx): Seq[String] = pattern match {
    case NameEx(name)       => Seq(name)
    case OperEx(_, xs @ _*) => xs.flatMap(namesOf)
    case _                  => Seq()
  }
}
