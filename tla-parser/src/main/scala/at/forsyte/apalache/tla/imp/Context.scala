package at.forsyte.apalache.tla.imp

import at.forsyte.apalache.tla.lir.oper.TlaOper
import at.forsyte.apalache.tla.lir._
import at.forsyte.apalache.tla.lir.io.UTFPrinter

import scala.annotation.tailrec
import tla2sany.semantic.SymbolNode
import java.util.concurrent.atomic.AtomicInteger

/**
 * A unit that a context can hold, e.g., a TLA+ declaration.
 */
sealed abstract class ContextUnit {
  def name: String
}

/**
 * The most common case of a context unit is a TLA+ declaration.
 *
 * @param decl
 *   the attached declaration
 */
case class DeclUnit(decl: TlaDecl) extends ContextUnit {
  override def name: String = decl.name
}

/**
 * This is a declaration that serves as an alias for an operator in the standard library, e.g., if the user writes I =
 * INSTANCE Integers and then I!+(a, b), then I!+ is an alias for TlaArithOper.plus.
 *
 * @param alias
 *   the alias
 * @param oper
 *   a built-in operator that is bound to the alias.
 */
case class OperAliasUnit(alias: String, oper: TlaOper) extends ContextUnit {
  override def name: String = alias
}

/**
 * This is a declaration that serves as an alias for a value in the standard library. Although TLA+ does not distinguish
 * between values and operators, we do.
 *
 * @param alias
 *   the alias
 * @param tlaValue
 *   a TLA+ value to associate with the alias
 */
case class ValueAliasUnit(alias: String, tlaValue: TlaValue) extends ContextUnit {
  override def name: String = alias
}

/**
 * An empty declaration. We use NoneUnit to avoid redundancy when need Option[ContextUnit].
 */
case class NoneUnit() extends ContextUnit {
  override val name: String = ""
}

/**
 * A translation context that contains the definitions of: constants, variables, and operators, as well as lexical
 * bindings of local operators and formal parameters. A context guarantees to store definitions in the order, in which
 * they have been added into the context. Local bindings are keyed by SANY node identity, so equal source names in
 * different lexical scopes remain distinct.
 *
 * The contexts are immutable, that is, push creates a new context.
 *
 * @author
 *   konnov
 */
trait Context {

  /**
   * Append a declaration unit in the context.
   *
   * @param unit
   *   a declaration unit
   * @return
   *   a new context that contains the declarations of this context and the new unit
   */
  def push(unit: ContextUnit): Context

  /**
   * Get all declarations in the context, in the same order as they were added to the context.
   *
   * @return
   *   a list of declaration units
   */
  def declarations: List[ContextUnit]

  /**
   * Find a declaration that is associated with the name. If the context is given a lookup prefix "A!B!C", then
   * lookup("x") will try "A!B!C!x", "B!C!x", "C!x", "x", in that order.
   *
   * @param name
   *   a name that may be prefixed with instance names, e.g., A!B!x
   * @return
   *   the declaration, if found
   */
  def lookup(name: String): ContextUnit

  /**
   * Bind a SANY symbol in this lexical scope. If its source name is already in scope, alpha-convert it to a fresh
   * internal name, as required when separately legal definitions are combined (Specifying Systems, Section 17.5). The
   * mapping is keyed by SANY node identity, not by the source name, so references to an outer symbol with the same name
   * are not affected.
   *
   * @param proposedName
   *   an explicit internal name for special binding forms; if empty, choose the source name or alpha-convert it
   */
  def bindSymbol(node: SymbolNode, proposedName: Option[String] = None): Context

  /** Return the internal name assigned to a bound SANY symbol, or its source name if it was not renamed. */
  def symbolName(node: SymbolNode): String

  /**
   * Return a copy of the context that is tuned to the lookup prefix, e.g., ["A", "B", "C"]. This lookup prefix is used
   * for resolving declaration names, see lookup.
   * @param prefix
   *   a sequence of instance names.
   * @return
   *   a copy of the context
   */
  def setLookupPrefix(prefix: List[String]): Context

  /**
   * Get the lookup prefix that represents the instantiation path from the root module down to the instances
   *
   * @return
   *   the sequence of instance names
   */
  val lookupPrefix: List[String]

  /**
   * Add all definitions from the other context. We assume that the keys in the both contexts do not intersect. If the
   * keys intersect, an implementation is free to throw an IllegalStateException at some point...
   *
   * @param other
   *   the other context
   */
  def disjointUnion(other: Context): Context

  /** The state used by `mkQualifiedNameIfAsked`. */
  protected def useQualifiedNames: Boolean

  /**
   * Sometimes, the importer has to add a prefix to a declaration name, to guarantee the name uniqueness. For instance,
   * when we translate a LOCAL operator as a LET-IN expression, we may introduce a name collision. Node translators may
   * add the lookup prefix, when this flag is set to true.
   *
   * @param flag
   *   whether to add the lookup prefix to names.
   * @return
   *   a new context that has the flag set to the value.
   */
  def setUseQualifiedNames(flag: Boolean): Context

  /**
   * Return `fullName`, or prepend `lookupPrefix` to `localName` when qualified names are enabled. Name resolution by
   * `lookup` is independent of this choice.
   *
   * @param fullName
   *   the full SANY name, including any instance path
   * @param localName
   *   the operator name without its instance path
   */
  def mkQualifiedNameIfAsked(fullName: String, localName: String): String = {
    if (useQualifiedNames) {
      (lookupPrefix :+ localName).mkString("!")
    } else {
      fullName
    }
  }
}

object Context {

  // A fresh-name supply shared by all contexts derived from one module-level context. SANY node UIDs are process-global
  // allocation IDs and are not stable across imports, so they must not be used in generated names.
  private class BinderNameProvider {
    private val counter = new AtomicInteger(0)

    def next(): Int = counter.incrementAndGet()
  }

  /**
   * Create a new context, i.e., use Context().
   */
  def apply(): Context = {
    new ContextImpl(List(), false, List(), Map(), Map(), Set(), new BinderNameProvider)
  }

  def apply(mod: TlaModule): Context = {
    var context = mod.constDeclarations.foldLeft(Context()) { (c, d) =>
      c.push(DeclUnit(d))
    }
    context = mod.varDeclarations.foldLeft(context) { (c, d) =>
      c.push(DeclUnit(d))
    }
    context = mod.operDeclarations.foldLeft(context) { (c, d) =>
      c.push(DeclUnit(d))
    }
    context = mod.assumeDeclarations.foldLeft(context) { (c, d) =>
      c.push(DeclUnit(d))
    }
    context
  }

  // the actual implementation that otherwise would have disclosed the implementation details via its constructor.
  private class ContextImpl(
      val lookupPrefix: List[String],
      override val useQualifiedNames: Boolean,
      val revList: List[ContextUnit],
      val unitMap: Map[String, ContextUnit],
      val binderNames: Map[Int, String],
      val boundNames: Set[String],
      val nameProvider: BinderNameProvider)
      extends Context {
    // fwdList lazily stores values in the (expected) forward order, whereas revList stores the values
    // in the reverse order, which is optimized for push.
    private var fwdList: Option[List[ContextUnit]] = None

    def push(decl: ContextUnit): Context = {
      unitMap.get(decl.name).foreach {
        case dup if dup != decl =>
          val dupS = unitToString(dup)
          val declS = unitToString(decl)
          throw new MalformedSepecificationError(
              s"Found two different declarations with the same name [${decl.name}]: [$dupS] and [$declS].")

        case _ => () // do nothing
      }

      val newList = decl :: revList
      new ContextImpl(
          lookupPrefix,
          useQualifiedNames,
          newList,
          unitMap + (decl.name -> decl),
          binderNames,
          boundNames,
          nameProvider,
      )
    }

    override def bindSymbol(node: SymbolNode, proposedName: Option[String]): Context = {
      val uid = node.getUid
      if (binderNames.contains(uid)) {
        this
      } else {
        val sourceName = node.getName.toString

        def nameInScope(name: String): Boolean = {
          // A qualified name is already scoped by its instance path. Do not strip that path and mistake an unrelated
          // unqualified declaration for a collision.
          val declarationInScope =
            if (name.contains("!")) unitMap.contains(name)
            else lookup(name) != NoneUnit()
          boundNames.contains(name) || declarationInScope
        }

        val internalName = proposedName.getOrElse {
          @tailrec
          def freshName(): String = {
            // A dollar sign cannot occur in a user identifier. The import-local counter makes the name deterministic
            // across repeated imports, while the collision check also protects contexts with independent providers.
            val candidate = sourceName + "$" + nameProvider.next()
            if (nameInScope(candidate)) freshName() else candidate
          }

          if (nameInScope(sourceName)) freshName() else sourceName
        }
        new ContextImpl(
            lookupPrefix,
            useQualifiedNames,
            revList,
            unitMap,
            binderNames + (uid -> internalName),
            boundNames + sourceName + internalName,
            nameProvider,
        )
      }
    }

    override def symbolName(node: SymbolNode): String = {
      binderNames.getOrElse(node.getUid, node.getName.toString)
    }

    private def unitToString: ContextUnit => String = {
      case DeclUnit(d)            => UTFPrinter(d)
      case OperAliasUnit(_, oper) => oper.name
      case u                      => u.toString
    }

    override def lookup(name: String): ContextUnit = {
      @tailrec
      def findRec(qname: String): ContextUnit = {
        unitMap.get(qname) match {
          case Some(u) => u

          case None =>
            val index = qname.indexOf("!")
            if (index < 0) {
              NoneUnit()
            } else {
              findRec(qname.substring(index + 1))
            }
        }
      }

      val fullname = (lookupPrefix :+ name).mkString("!")
      findRec(fullname)
    }

    override def setLookupPrefix(prefix: List[String]): Context = {
      new ContextImpl(prefix, useQualifiedNames, revList, unitMap, binderNames, boundNames, nameProvider)
    }

    def declarations: List[ContextUnit] = {
      fwdList match {
        case Some(list) =>
          list

        case None =>
          val list = revList.reverse
          fwdList = Some(list)
          list
      }
    }

    override def disjointUnion(other: Context): Context = {
      other match {
        case that: ContextImpl =>
          new ContextImpl(
              lookupPrefix,
              useQualifiedNames,
              revList ++ that.revList,
              unitMap ++ that.unitMap,
              binderNames ++ that.binderNames,
              boundNames ++ that.boundNames,
              nameProvider,
          )

        case _ =>
          // we could have implemented it, but there is only one implementation of Context.
          throw new RuntimeException("Merging two different implementations of Context...")
      }
    }

    override def setUseQualifiedNames(flag: Boolean): Context = {
      new ContextImpl(lookupPrefix, flag, revList, unitMap, binderNames, boundNames, nameProvider)
    }
  }
}
