package at.forsyte.apalache.tla.imp

import at.forsyte.apalache.io.annotations.store._
import at.forsyte.apalache.tla.imp.src.SourceLocation
import at.forsyte.apalache.tla.lir.src.SourceStore
import at.forsyte.apalache.tla.lir._
import com.typesafe.scalalogging.LazyLogging
import tla2sany.semantic.{FormalParamNode, InstanceNode, ModuleNode, OpDefNode, Subst}

import scala.jdk.CollectionConverters._
import UntypedPredefs._

/**
 * Translate a tla2tools ModuleNode to a TlaModule.
 *
 * @param flatten
 *   if true, the module contains the declarations that come from EXTENDS and INSTANCE, as SANY gives them. If false,
 *   the module contains only its own declarations, the names of the modules it extends, and a [[TlaInstanceDecl]] per
 *   INSTANCE. The operator bodies are the same in both cases.
 *
 * @author
 *   konnov
 */
class ModuleTranslator(
    sourceStore: SourceStore,
    annotationStore: AnnotationStore,
    flatten: Boolean = true)
    extends LazyLogging {
  private val annotationExtractor = new AnnotationExtractor(annotationStore)

  def translate(node: ModuleNode): TlaModule = {
    var context = node.getConstantDecls.toList.foldLeft(Context()) { (ctx, node) =>
      val decl = TlaConstDecl(node.getName.toString)
      sourceStore.add(decl.ID, SourceLocation(node.getLocation))
      annotationExtractor.parseAndSave(decl.ID, node)
      ctx.push(DeclUnit(decl))
    }
    context = node.getVariableDecls.toList.foldLeft(context) { (ctx, node) =>
      val decl = TlaVarDecl(node.getName.toString)
      sourceStore.add(decl.ID, SourceLocation(node.getLocation))
      annotationExtractor.parseAndSave(decl.ID, node)
      ctx.push(DeclUnit(decl))
    }

    // Find the definitions that stem from the standard modules and declare them as aliases of the built-in operators
    context = addAliasesOfBuiltins(context, "", node)

    // Translate the operator definitions. Importantly, SANY gives us the operator definitions so that
    // if a definition A uses a definition B, then B comes before A.
    // However, this rule does not apply to the operator definitions that are declared in module instances,
    // as their bodies are rewritten by the substitution rules.
    val opDefs = node.getOpDefs.toList

    def eachOpDefFirstPass(ctx: Context, opDef: OpDefNode): Context = {
      context.lookup(opDef.getName.toString) match {
        case d: DeclUnit =>
          throw new SanyImporterException("Duplicate definition: " + d.name)

        case NoneUnit() =>
          // translate only the user-defined operators, skip the aliases
          val decl = NullOpDefTranslator().translate(opDef)
          ctx.push(DeclUnit(decl))

        case _ => ctx // skip the aliases
      }
    }

    context = opDefs.foldLeft(context)(eachOpDefFirstPass)

    // second pass: produce the actual operator bodies and do substitution
    for (opDef <- opDefs) {
      context.lookup(opDef.getName.toString) match {
        case DeclUnit(decl: TlaOperDecl) =>
          val lookupPrefix = opDef.getName.toString.split("!").dropRight(1) // find the instance names
          // the expression translator should lookup using the lookupPrefix
          val adjustedContext = context.setLookupPrefix(lookupPrefix.toList)
          val defTranslator =
            OpDefTranslator(sourceStore, annotationStore, adjustedContext)
          val updatedDecl = defTranslator.translate(opDef)
          // copy the structures from the updated definition
          decl.isRecursive = updatedDecl.isRecursive
          decl.formalParams = updatedDecl.formalParams
          decl.body = updatedDecl.body
          sourceStore.find(updatedDecl.ID) match {
            case None =>
              // to guarantee that we do not forget the source location, fail fast
              throw new SanyImporterException(
                  "No source location for: " + updatedDecl.name
              )
            case Some(loc) =>
              sourceStore.add(decl.ID, loc)
          }
          annotationStore.get(updatedDecl.ID).foreach { annotations =>
            annotationStore += decl.ID -> annotations
          }

          // TODO(igor) temporary bugfix for the issue #130. Remove as soon as it is fixed in tla2tools.
          // https://github.com/apalache-mc/apalache/issues/130
          workaroundMarkRecursive(Set(decl), decl.body)

        case _ => () // XXX: do something?
      }
    }

    // translate assumptions after the operator definitions, as the assumptions may use the operators
    context = node.getAssumptions.toList.foldLeft(context) { (ctx, node) =>
      val decl =
        AssumeTranslator(sourceStore, annotationStore, ctx).translate(node)
      sourceStore.add(decl.ID, SourceLocation(node.getLocation))
      ctx.push(DeclUnit(decl))
    }

    // filter out the aliases, keep only the user definitions and declarations
    val actualDefs = context.declarations.collect({ case DeclUnit(d) => d })
    if (flatten) {
      new TlaModule(node.getName.toString, actualDefs)
    } else {
      unflatten(node, context, actualDefs)
    }
  }

  /**
   * Keep only the declarations that are written in this module, and add the names of the extended modules and the
   * instance declarations. SANY lists the declarations of the extended modules in `node` too, as the same objects, and
   * marks the instantiated operator definitions with a source.
   */
  private def unflatten(node: ModuleNode, context: Context, actualDefs: Seq[TlaDecl]): TlaModule = {
    if (node.getInnerModules.nonEmpty) {
      throw new SanyImporterException(
          s"Module ${node.getName} contains inner modules, which cannot be translated without flattening."
            + " Put each module in a file of its own."
      )
    }
    // all modules that `node` extends, directly or not
    val extended = node.getExtendedModuleSet(true).asScala.toSeq
    // The nodes of this module that do not come from an extended module. SANY nodes are compared by identity.
    def own[A](nodesOf: ModuleNode => Array[A]): Seq[A] = {
      val inherited = extended.flatMap(nodesOf(_)).toSet
      nodesOf(node).toSeq.filterNot(inherited.contains)
    }

    val ownNames = (own(_.getConstantDecls).map(_.getName.toString)
      ++ own(_.getVariableDecls).map(_.getName.toString)
      ++ own(_.getOpDefs).filterNot(_.hasSource).map(_.getName.toString)).toSet
    // translate() pushes the assumptions in the order of node.getAssumptions, after all other declarations
    val assumes = node.getAssumptions.toSeq.zip(actualDefs.collect { case d: TlaAssumeDecl => d })
    val ownAssumes = own(_.getAssumptions).toSet
    val ownAssumeDecls = assumes.collect { case (a, d) if ownAssumes.contains(a) => d }
    val ownDecls = actualDefs.filter {
      case d: TlaAssumeDecl => ownAssumeDecls.exists(_ eq d)
      case d                => ownNames.contains(d.name)
    }

    val instances = own(_.getInstances).map(translateInstance(context, _))
    // TLA+ requires a definition to come before its uses, so the source order is a dependency order.
    // It also places each INSTANCE before the operators that use it, which no name-based sorting could do
    // for an unnamed INSTANCE.
    val inSourceOrder = (ownDecls ++ instances).sortBy { d =>
      sourceStore.find(d.ID).map(loc => (loc.region.start.line, loc.region.start.column)).getOrElse((Int.MaxValue, 0))
    }
    // only the modules in the EXTENDS of `node`
    val extendsNames = node.getExtendedModuleSet(false).asScala.map(_.getName.toString).toSeq.sorted
    TlaModule(node.getName.toString, inSourceOrder, extendsNames)
  }

  private def translateInstance(context: Context, inst: InstanceNode): TlaInstanceDecl = {
    // Temporary hack: read InstanceNode's package-private fields until TLC exposes
    // public getters for instance parameters and substitutions.
    //
    // See: https://github.com/tlaplus/tlaplus/issues/1565
    def field[A](name: String): A = {
      val f = classOf[InstanceNode].getDeclaredField(name)
      f.setAccessible(true)
      f.get(inst).asInstanceOf[A]
    }
    val paramNodes = field[Array[FormalParamNode]]("params").toList
    val instanceContext = paramNodes.foldLeft(context) { (ctx, param) =>
      ctx.bindSymbol(param)
    }
    val exprTranslator = ExprOrOpArgNodeTranslator(sourceStore, annotationStore, instanceContext, OutsideRecursion())
    val params = paramNodes.map(FormalParamTranslator(instanceContext).translate)
    val substs = field[Array[Subst]]("substs").toSeq.map { s =>
      s.getOp.getName.toString -> exprTranslator.translate(s.getExpr)
    }
    val decl = TlaInstanceDecl(
        Option(inst.getName).map(_.toString),
        params,
        inst.getModule.getName.toString,
        substs,
        inst.isLocal,
    )
    sourceStore.add(decl.ID, SourceLocation(inst.getLocation))
    decl
  }

  private def addAliasesOfBuiltins(
      ctx: Context,
      instancePrefix: String,
      node: ModuleNode): Context = {
    // declare a library definition as an operator alias
    def subDef(
        ctx: Context,
        modName: String,
        alias: String,
        opDefNode: OpDefNode): Context = {
      val opName = opDefNode.getName.toString.intern()
      var newCtx = ctx
      StandardLibrary.libraryOperators.get((modName, opName)).collect { case oper =>
        newCtx = newCtx.push(OperAliasUnit(alias, oper))
      }
      StandardLibrary.globalOperators.get(opName).collect { case oper =>
        newCtx = newCtx.push(OperAliasUnit(alias, oper))
      }
      StandardLibrary.libraryValues.get((modName, opName)).collect { case value =>
        newCtx = newCtx.push(ValueAliasUnit(alias, value))
      }
      newCtx
    }

    def alias(d: OpDefNode): String = {
      val name = d.getName.toString.intern()
      // add the prefix of this instance, e.g., A!B!
      if (instancePrefix == "") name else instancePrefix + "!" + name
    }

    // add aliases for the definitions inside the module
    val modName = node.getName.toString
    var newCtx = node.getOpDefs.foldLeft(ctx) { (c, d) =>
      subDef(c, modName, alias(d), d)
    }

    // add aliases for the definitions in the modules that this one EXTENDS
    val extendedModules = node.getExtendedModuleSet.asScala.toList
    newCtx = extendedModules.foldLeft(newCtx) { (c, m) =>
      addAliasesOfBuiltins(c, instancePrefix, m)
    }

    // add aliases for the definitions that come from the INSTANCE declarations
    def eachInstance(ctx: Context, inst: InstanceNode): Context = {
      // These are the definitions that come from INSTANCE Naturals, Sequences, etc.
      // Declare operator aliases for them, which will be substituted with the operators by OpApplTranslator.
      // TODO: we do not process parameterized instances here
      var longPrefix = if (inst.getName == null) "" else inst.getName.toString
      longPrefix =
        if (instancePrefix == "") longPrefix
        else instancePrefix + "!" + longPrefix
      addAliasesOfBuiltins(ctx, longPrefix, inst.getModule)
    }

    node.getInstances.toList.foldLeft(newCtx)(eachInstance)
  }

  /**
   * This is a temporary bugfix for the issue 130: https://github.com/apalache-mc/apalache/issues/130 TODO(igor) Once it
   * is fixed in SANY, remove this method. This method does not detect mutually recursive operators, but I have never
   * seen mutual recursion in TLA+.
   *
   * @param declared
   *   the set of names that have been introduced at higher levels.
   */
  private def workaroundMarkRecursive(
      declared: Set[TlaOperDecl],
      ex: TlaEx): Unit = {
    ex match {
      case NameEx(name) =>
        declared.find(_.name == name).foreach {
          // the operator is used inside its own definition, mark as recursive
          d =>
            if (!d.isRecursive) {
              logger.warn(
                  s"WORKAROUND #130: labelling operator $name as recursive, though SANY did not tell us so."
              )
              d.isRecursive = true
            }
        }

      case LetInEx(body, defs @ _*) =>
        for (d <- defs) {
          // go inside the definition and mark it recursive if needed
          workaroundMarkRecursive(declared + d, d.body)
        }

        // traverse the body for nested LET-IN definitions
        workaroundMarkRecursive(declared, body)

      case OperEx(_, args @ _*) =>
        // traverse the arguments for nested LET-IN definitions
        args.foreach(workaroundMarkRecursive(declared, _))

      case _ => () // a terminal expression
    }
  }
}

object ModuleTranslator {

  def apply(
      sourceStore: SourceStore,
      annotationStore: AnnotationStore,
      flatten: Boolean = true): ModuleTranslator = {
    new ModuleTranslator(sourceStore, annotationStore, flatten)
  }
}
