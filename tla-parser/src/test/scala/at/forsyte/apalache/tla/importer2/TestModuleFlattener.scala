package at.forsyte.apalache.tla.importer2

import at.forsyte.apalache.io.annotations.AnnotationStr
import at.forsyte.apalache.io.annotations.store.findAnnotation
import at.forsyte.apalache.io.lir.{PrettyWriter, TextLayout}
import at.forsyte.apalache.tla.imp.SanySemanticException
import at.forsyte.apalache.tla.lir.{LetInEx, OperEx, TlaModule, TlaOperDecl}
import at.forsyte.apalache.tla.lir.transformations.impl.IdleTracker
import at.forsyte.apalache.tla.lir.transformations.standard.IncrementalRenaming
import org.junit.runner.RunWith
import org.scalatestplus.junit.JUnitRunner

import java.io.{PrintWriter, StringWriter}
import scala.io.Source

/**
 * The tests compare the text of a flat module with the expected text. The printer writes `I!Op` as `I_i_Op` and always
 * prints `/=` and other operators consistently. The tests of the package `imp` provide many additional cases; see
 * [[TestFlattenedInstances]].
 */
@RunWith(classOf[JUnitRunner])
class TestModuleFlattener extends FlatteningTestBase {

  // ------- EXTENDS and names -------

  test("EXTENDS and LOCAL") {
    assertFlat(
        """---- MODULE M ----
          |LOCAL Hidden(i) == i
          |A == Hidden(1)
          |THEOREM A = 1
          |====""",
        """---- MODULE Root ----
          |EXTENDS M
          |Hidden == 2
          |B == A
          |====""",
    )("""A == LET Hidden_1(i) == i IN Hidden_1(1)
        |Hidden == 2
        |B == A""")
  }

  test("assumptions of a module that is extended twice") {
    assertFlat(
        """---- MODULE M ----
          |CONSTANT N
          |ASSUME Positive == N /= 0
          |====""",
        """---- MODULE Root ----
          |EXTENDS M
          |---- MODULE Inner ----
          |====
          |A == Positive
          |====""",
    )("""CONSTANT N
        |A == N /= 0
        |ASSUME Positive == N /= 0""")
  }

  // F(x) == x is fine in Lib, but the root module has a variable x
  private val libWithParams =
    """---- MODULE Lib ----
      |F(x) == x
      |G(x) == x
      |===="""

  private val rootWithVariable =
    """---- MODULE Root ----
      |EXTENDS Lib
      |VARIABLE x
      |Init == x = F(1) /\ x = G(2)
      |===="""

  test("rename the parameters of an extended module") {
    assertFlat(libWithParams, rootWithVariable)(
        """VARIABLE x
          |F(x_1) == x_1
          |G(x_1) == x_1
          |Init == x = F(1) /\ x = G(2)"""
    )
  }

  test("new names stay different after IncrementalRenaming") {
    val flat = flatten(libWithParams, rootWithVariable)
    val renamed = new IncrementalRenaming(new IdleTracker).renameInModule(flat)
    val parameter = renamed.operDeclarations.find(_.name == "F").get.formalParams.head.name
    assert(parameter != "x")
  }

  test("rename the LET definitions of an extended module") {
    assertFlat(
        """---- MODULE Lib ----
          |F(S) == LET x == CHOOSE y \in S: TRUE IN x
          |====""",
        """---- MODULE Root ----
          |EXTENDS Lib
          |VARIABLE x
          |Init == x = F({1})
          |====""",
    )("""VARIABLE x
        |F(S) == LET x_1 == CHOOSE y \in S: TRUE IN x_1
        |Init == x = F({1})""")
  }

  test("rename the bound variables of an extended module") {
    assertFlat(
        """---- MODULE Lib ----
          |F(S) == \A x \in S: x \in S
          |====""",
        """---- MODULE Root ----
          |EXTENDS Lib
          |VARIABLE x
          |Init == x = 1 /\ F({1})
          |====""",
    )("""VARIABLE x
        |F(S) == \A x_1 \in S: x_1 \in S
        |Init == x = 1 /\ F({1})""")
  }

  test("the names depend on the module that extends the definitions") {
    val lib =
      """---- MODULE Lib ----
        |F == LET x == 1 IN <<x, x>>
        |G == LET y == 2 IN <<y, y>>
        |===="""
    val a = "---- MODULE A ----\nEXTENDS Lib\nVARIABLE x\n===="
    val b = "---- MODULE B ----\nEXTENDS Lib\nVARIABLE y\n===="

    assertFlat(lib, a)(
        """VARIABLE x
          |F == LET x_1 == 1 IN <<x_1, x_1>>
          |G == LET y == 2 IN <<y, y>>"""
    )
    assertFlat(lib, b)(
        """VARIABLE y
          |F == LET x == 1 IN <<x, x>>
          |G == LET y_1 == 2 IN <<y_1, y_1>>"""
    )
    assertFlat(lib, a, b, "---- MODULE Root ----\nEXTENDS A, B\n====")(
        """VARIABLE x
          |VARIABLE y
          |F == LET x_1 == 1 IN <<x_1, x_1>>
          |G == LET y_1 == 2 IN <<y_1, y_1>>"""
    )
  }

  test("keep the same name in different scopes") {
    assertFlat("""---- MODULE Root ----
        |A == LET x == 1 IN x
        |B == LET x == 2 IN x
        |C == LET x == 1 Y == x IN Y
        |====""")(
        """A == LET x == 1 IN x
          |B == LET x == 2 IN x
          |C == LET x == 1 Y == x IN Y"""
    )
  }

  test("a bound variable with the name of its LET definition") {
    assertFlat("""---- MODULE Root ----
        |F(S) == LET x == CHOOSE x \in S: TRUE IN x
        |====""")(
        """F(S) == LET x == CHOOSE x_1 \in S: TRUE IN x"""
    )
  }

  test("SANY does not allow shadowing inside a module") {
    assertThrows[SanySemanticException] {
      flatten("""---- MODULE Root ----
          |VARIABLE x
          |F == LET x == 1 IN x
          |====""")
    }
  }

  // ------- EXCEPT and @ -------

  test("@ is replaced with the previous value") {
    assertFlat("""---- MODULE Root ----
        |VARIABLE f
        |A == [f EXCEPT ![1][2] = <<@, [f EXCEPT ![3] = @]>>, !.b = {@}]
        |====""")(
        """VARIABLE f
          |A == [ f EXCEPT ![1][2] = <<f[1][2], [ f EXCEPT ![3] = f[3] ]>>, !.b = { f.b } ]"""
    )
  }

  test("@ includes the earlier updates that may change the same place") {
    assertFlat("""---- MODULE Root ----
        |EXTENDS Integers
        |VARIABLE f
        |A(i, j) == [f EXCEPT ![i] = @ + 1, ![j] = @ + 2]
        |B(i, j) == [f EXCEPT ![i].a = 1, ![j].b = @, ![i] = @]
        |C(i) == [f EXCEPT ![1] = 1, ![i] = 2, ![2] = @]
        |====""")(
        """VARIABLE f
          |A(i, j) == [ f EXCEPT ![i] = f[i] + 1, ![j] = [ f EXCEPT ![i] = f[i] + 1 ][j] + 2 ]
          |B(i, j) ==
          |  [ f EXCEPT ![i].a = 1, ![j].b = f[j].b, ![i] = [ f EXCEPT ![i].a = 1, ![j].b = f[j].b ][i] ]
          |C(i) == [ f EXCEPT ![1] = 1, ![i] = 2, ![2] = [ f EXCEPT ![1] = 1, ![i] = 2 ][2] ]"""
    )
  }

  // ------- INSTANCE ... WITH -------

  private val moduleWithConst =
    """---- MODULE M ----
      |CONSTANT P
      |Test == P
      |===="""

  test("WITH expressions refer to the operators of the instantiating module") {
    assertFlat(
        moduleWithConst,
        """---- MODULE N ----
          |CONSTANT F
          |G == 1
          |I == INSTANCE M WITH P <- <<F, G>>
          |====""",
        """---- MODULE Root ----
          |G == 2
          |J == INSTANCE N WITH F <- G
          |====""",
    )("""G == 2
        |J_i_G == 1
        |J_i_I_i_Test == <<G, J_i_G>>""")
  }

  test("WITH expressions refer to the operators of the instantiating module that is extended") {
    // Root and N extend the same module, but J!G is not G
    assertFlat(
        moduleWithConst,
        """---- MODULE Base ----
          |CONSTANT F
          |G == F
          |I == INSTANCE M WITH P <- <<F, G>>
          |====""",
        """---- MODULE N ----
          |EXTENDS Base
          |====""",
        """---- MODULE Root ----
          |EXTENDS Base
          |J == INSTANCE N WITH F <- G
          |====""",
    )("""CONSTANT F
        |G == F
        |I_i_Test == <<F, G>>
        |J_i_G == G
        |J_i_I_i_Test == <<G, J_i_G>>""")
  }

  test("WITH expressions of an unnamed INSTANCE inside a named one") {
    assertFlat(
        moduleWithConst,
        """---- MODULE N ----
          |CONSTANT F
          |G == 1
          |INSTANCE M WITH P <- <<F, G>>
          |====""",
        """---- MODULE Root ----
          |G == 2
          |J == INSTANCE N WITH F <- G
          |====""",
    )("""G == 2
        |J_i_G == 1
        |J_i_Test == <<G, J_i_G>>""")
  }

  test("WITH expressions of LET and LOCAL instances inside a named INSTANCE") {
    assertFlat(
        moduleWithConst,
        """---- MODULE N ----
          |CONSTANT F
          |G == 1
          |LOCAL K == INSTANCE M WITH P <- <<F, G>>
          |InLocal == K!Test
          |InLet == LET Z == INSTANCE M WITH P <- <<F, G>> IN Z!Test
          |====""",
        """---- MODULE Root ----
          |G == 2
          |J == INSTANCE N WITH F <- G
          |====""",
    )("""G == 2
        |J_i_G == 1
        |J_i_InLocal == LET Test == <<G, J_i_G>> IN Test
        |J_i_InLet == LET Z_i_Test == <<G, J_i_G>> IN Z_i_Test""")
  }

  test("WITH does not replace parameters and bound variables of the same name") {
    // F is a constant in N, whereas it is a parameter, a bound variable, or an operator in M
    assertFlat(
        """---- MODULE M ----
          |CONSTANT P
          |Param(F) == <<P, F>>
          |HigherOrderParam(F(_)) == <<P, F(1)>>
          |BoundVar == { <<P, F>>: F \in {1} }
          |====""",
        """---- MODULE N ----
          |CONSTANT F
          |I == INSTANCE M WITH P <- F
          |====""",
        """---- MODULE Root ----
          |G == 42
          |J == INSTANCE N WITH F <- G
          |====""",
    )("""G == 42
        |J_i_I_i_Param(F) == <<G, F>>
        |J_i_I_i_HigherOrderParam(F(_)) == <<G, F(1)>>
        |J_i_I_i_BoundVar == { <<G, F>>: F \in {1} }""")
  }

  test("WITH does not replace LET definitions of the same name") {
    assertFlat(
        """---- MODULE M ----
          |CONSTANT P(_)
          |Test == LET F(x) == P(x) IN F(1)
          |====""",
        """---- MODULE N ----
          |CONSTANT F(_)
          |I == INSTANCE M WITH P <- F
          |====""",
        """---- MODULE Root ----
          |G(x) == 42
          |J == INSTANCE N WITH F <- G
          |Result == J!I!Test
          |====""",
    )("""G(x) == 42
        |J_i_I_i_Test == LET F(x) == G(x) IN F(1)
        |Result == J_i_I_i_Test""")
  }

  test("bound variables do not capture the names in WITH") {
    assertFlat(
        """---- MODULE M ----
          |CONSTANT S
          |A == \E x \in S: x = S
          |B(T) == \A x \in T: S = x
          |C(T) == LET x == CHOOSE y \in T: TRUE IN <<x, S>>
          |====""",
        """---- MODULE Root ----
          |VARIABLE x
          |I == INSTANCE M WITH S <- x
          |Test == \A y \in {1}: LET J == INSTANCE M WITH S <- {y} IN <<I!A, J!A, J!B({2}), J!C({2})>>
          |====""",
    )("""VARIABLE x
        |I_i_A == \E x_1 \in x: x_1 = x
        |I_i_B(T) == \A x_1 \in T: x = x_1
        |I_i_C(T) == LET x_1 == CHOOSE y \in T: TRUE IN <<x_1, x>>
        |Test ==
        |  \A y \in {1}:
        |    LET J_i_A == \E x_1 \in {y}: x_1 = {y}
        |        J_i_B(T) == \A x_1 \in T: {y} = x_1
        |        J_i_C(T) == LET x_1 == CHOOSE y_1 \in T: TRUE IN <<x_1, {y}>>
        |    IN <<I_i_A, J_i_A, J_i_B({2}), J_i_C({2})>>""")
  }

  // ------- INSTANCE with parameters -------

  test("the instance parameters are passed to the operators of the same instance") {
    assertFlat(
        """---- MODULE M ----
          |CONSTANT N
          |Add(i) == <<i, N>>
          |Apply(F(_)) == F(1)
          |A == Add(1)
          |B == Apply(Add)
          |====""",
        """---- MODULE Root ----
          |I(N) == INSTANCE M
          |C == I(5)!A
          |====""",
    )("""I_i_Add(N, i) == <<i, N>>
        |I_i_Apply(N, F(_)) == F(1)
        |I_i_A(N) == I_i_Add(N, 1)
        |I_i_B(N) == (LET Add(i) == <<i, N>> IN I_i_Apply(N, Add))
        |C == I_i_A(5)""")
  }

  test("nested instances with parameters") {
    assertFlat(
        """---- MODULE M ----
          |VARIABLE N
          |---- MODULE Inner ----
          |VARIABLE v
          |A(i) == <<i, v, N>>
          |====
          |K(v) == INSTANCE Inner
          |B(v) == K(v)!A(1)
          |====""",
        """---- MODULE Root ----
          |VARIABLE x
          |I(v) == INSTANCE M WITH N <- v
          |C == I(x)!K(2)!A(3)
          |====""",
    )("""VARIABLE x
        |I_i_K_i_A(v, v_1, i) == <<i, v_1, v>>
        |I_i_B(v, v_1) == I_i_K_i_A(v, v_1, 1)
        |C == I_i_K_i_A(x, 2, 3)""")
  }

  // ------- LET and LOCAL instances -------

  private val moduleWithTwoOperators =
    """---- MODULE M ----
      |CONSTANT P
      |Small == P
      |Big == Small
      |===="""

  test("LET and LOCAL instances of a module without constants and variables") {
    assertFlat(
        """---- MODULE M ----
          |Small == 1
          |Big == Small
          |====""",
        """---- MODULE Root ----
          |Small == 2
          |LOCAL K == INSTANCE M
          |InLocal == K!Big
          |InLet == LET Z == INSTANCE M IN Z!Big
          |====""",
    )("""Small == 2
        |K_i_Small == 1
        |K_i_Big == K_i_Small
        |InLocal == K_i_Big
        |InLet == LET Z_i_Small == 1 Z_i_Big == Z_i_Small IN Z_i_Big""")
  }

  test("LET and LOCAL instances do not clash with the operators of the root module") {
    assertFlat(
        moduleWithTwoOperators,
        """---- MODULE N ----
          |LOCAL K == INSTANCE M WITH P <- 1
          |InLocal == K!Big
          |InLet == LET Z == INSTANCE M WITH P <- 1 IN Z!Big
          |====""",
        """---- MODULE Root ----
          |Small == 2
          |Z == INSTANCE M WITH P <- 2
          |J == INSTANCE N
          |====""",
    )("""Small == 2
        |Z_i_Small == 2
        |Z_i_Big == Z_i_Small
        |J_i_InLocal == LET Big == LET Small_1 == 1 IN Small_1 IN Big
        |J_i_InLet == LET Z_i_Small_1 == 1 Z_i_Big_1 == Z_i_Small_1 IN Z_i_Big_1""")
  }

  test("a LOCAL operator of an instantiated module (#576)") {
    assertFlat(
        """---- MODULE M ----
          |LOCAL a == {}
          |b == a
          |====""",
        """---- MODULE Root ----
          |I == INSTANCE M
          |c == I!b
          |====""",
    )("""I_i_b == LET a == {} IN a
        |c == I_i_b""")
  }

  test("a LOCAL instance and an operator of the same name in the root module (#3516)") {
    assertFlat(
        """---- MODULE M ----
          |VARIABLE u
          |Up == u' = u
          |Twice == Up /\ u = 1
          |====""",
        """---- MODULE Root ----
          |VARIABLE x
          |LOCAL J == INSTANCE M WITH u <- x
          |Up == x' = 7
          |Next == J!Twice
          |====""",
    )("""VARIABLE x
        |J_i_Up == x' = x
        |J_i_Twice == J_i_Up /\ x = 1
        |Up == x' = 7
        |Next == J_i_Twice""")
  }

  test("a LET instance inside a LOCAL instance (#3517)") {
    assertFlat(
        moduleWithTwoOperators,
        """---- MODULE N ----
          |VARIABLE x
          |Outer == LET Z == INSTANCE M WITH P <- x IN Z!Big
          |====""",
        """---- MODULE Root ----
          |VARIABLE x
          |LOCAL J == INSTANCE N WITH x <- x
          |Small == x = 100
          |Large == J!Outer
          |====""",
    )("""VARIABLE x
        |J_i_Outer == LET Z_i_Small == x Z_i_Big == Z_i_Small IN Z_i_Big
        |Small == x = 100
        |Large == J_i_Outer""")
  }

  test("LET contains only the operators of an instance that are used") {
    assertFlat(
        """---- MODULE M ----
          |CONSTANT N
          |A == N
          |B == <<A, 2>>
          |C == <<B, 3>>
          |====""",
        """---- MODULE Root ----
          |Test == LET I == INSTANCE M WITH N <- 1 IN I!B
          |Unused == LET I == INSTANCE M WITH N <- 1 Op == I!A IN 2
          |====""",
    )("""Test == LET I_i_A == 1 I_i_B == <<I_i_A, 2>> IN I_i_B
        |Unused == LET I_i_A == 1 Op == I_i_A IN 2""")
  }

  test("the operators of a LET instance are defined before they are used") {
    val names = Seq("Zeta", "Alpha", "Mike", "Bravo", "Yank", "Charlie", "Xray", "Delta")
    val definitions = names.zip("1" +: names).map { case (name, previous) => s"$name == $previous" }
    val flatDefinitions = names.zip("1" +: names.map("I_i_" + _)).map { case (name, previous) =>
      s"I_i_$name == $previous"
    }
    assertFlat(
        s"---- MODULE M ----\n${definitions.mkString("\n")}\n====",
        "---- MODULE Root ----\nResult == LET I == INSTANCE M IN I!Delta\n====",
    )(s"Result == LET ${flatDefinitions.mkString("\n")} IN I_i_Delta")
  }

  // ------- Unnamed instances -------

  test("operators of an unnamed INSTANCE that the root module redefines") {
    val flat = assertFlat(
        """---- MODULE M ----
          |EXTENDS Integers
          |VARIABLE x
          |vars == <<x>>
          |\* @type: Int => Int;
          |Inc(i) == i + 1
          |Test == <<vars, Inc(x)>>
          |====""",
        """---- MODULE Root ----
          |EXTENDS Integers
          |VARIABLE x
          |\* @type: Seq(Int);
          |vars == <<x, 2>>
          |\* @type: Int => Bool;
          |Inc(i) == i + 2
          |INSTANCE M
          |====""",
    )("""VARIABLE x
        |vars == <<x, 2>>
        |Inc(i) == i + 2
        |Test == <<LET vars_1 == <<x>> IN vars_1, LET Inc_1(i) == i + 1 IN Inc_1(x)>>""")

    // Inc in M has an annotation, but vars in M does not.
    // The flattened vars therefore inherits the annotation of vars in the root module.
    flat.operDeclarations.last.body match {
      case OperEx(_, LetInEx(_, vars), LetInEx(_, inc)) =>
        assert(typeOf(vars).contains("Seq(Int)"))
        assert(typeOf(inc).contains("Int => Int"))

      case ex => fail(s"Unexpected body: $ex")
    }
  }

  test("references to the assumptions of an instantiated module") {
    assertFlat(
        """---- MODULE M ----
          |CONSTANT N
          |ASSUME NIsOne == N = 1
          |====""",
        """---- MODULE Root ----
          |K == 1
          |INSTANCE M WITH N <- K
          |I == INSTANCE M WITH N <- 2
          |Test == <<NIsOne, I!NIsOne>>
          |====""",
    )("""K == 1
        |Test == <<K = 1, 2 = 1>>""")
  }

  // ------- Operators as arguments -------

  test("a constant operator as an argument") {
    assertFlat("""---- MODULE Root ----
        |CONSTANT Init0(_)
        |VARIABLE x
        |Apply(Op(_), y) == Op(y)
        |Init == Apply(Init0, x)
        |====""")(
        """CONSTANT Init0(_)
          |VARIABLE x
          |Apply(Op(_), y) == Op(y)
          |Init == Apply(Init0, x)"""
    )
  }

  private val moduleWithConstOperator =
    """---- MODULE M ----
      |CONSTANT Op(_)
      |VARIABLE x
      |Test == Op(x)
      |===="""

  test("a constant operator in place of a constant operator") {
    assertFlat(
        moduleWithConstOperator,
        """---- MODULE Root ----
          |CONSTANT Op(_)
          |VARIABLE x
          |I == INSTANCE M
          |Test == I!Test
          |====""",
    )("""CONSTANT Op(_)
        |VARIABLE x
        |I_i_Test == Op(x)
        |Test == I_i_Test""")
  }

  test("a constant operator in place of a constant operator in nested instances") {
    assertFlat(
        moduleWithConstOperator,
        """---- MODULE N ----
          |CONSTANT Op1(_)
          |VARIABLE y
          |I == INSTANCE M WITH Op <- Op1, x <- y
          |Test == I!Test
          |====""",
        """---- MODULE Root ----
          |CONSTANT Op2(_)
          |VARIABLE z
          |J == INSTANCE N WITH Op1 <- Op2, y <- z
          |Test == J!Test
          |====""",
    )("""CONSTANT Op2(_)
        |VARIABLE z
        |J_i_I_i_Test == Op2(z)
        |J_i_Test == J_i_I_i_Test
        |Test == J_i_Test""")
  }

  test("LAMBDA in place of a constant operator") {
    assertFlat(
        moduleWithConstOperator,
        """---- MODULE Root ----
          |VARIABLE x
          |I == INSTANCE M WITH Op <- LAMBDA y: {y}
          |====""",
    )("""VARIABLE x
        |I_i_Test == LET LAMBDA_(y) == {y} IN LAMBDA_(x)""")
  }

  test("a built-in operator in place of a constant operator") {
    assertFlat(
        """---- MODULE M ----
          |CONSTANT Op(_, _)
          |Test == Op(1, 2)
          |====""",
        """---- MODULE Root ----
          |EXTENDS Integers
          |I == INSTANCE M WITH Op <- +
          |====""",
    )("""I_i_Test == 1 + 2""")
  }

  // ------- Recursive functions and names of subexpressions -------

  test("a recursive function of an instantiated module") {
    assertFlat(
        """---- MODULE M ----
          |CONSTANT P
          |f[x \in {P}] == f[x]
          |====""",
        """---- MODULE Root ----
          |f == 42
          |I == INSTANCE M WITH P <- 1
          |====""",
    )("""f == 42
        |I_i_f[x \in {1}] == I_i_f[x]""")
  }

  test("names of subexpressions") {
    assertFlat(
        """---- MODULE M ----
          |CONSTANT N
          |K == {}
          |Pair == <<N, K>>
          |====""",
        """---- MODULE Root ----
          |A(x) == <<x, 2>>
          |B ==
          |  /\ 1 = 1
          |  /\ 2 = 2
          |K == 3
          |I == INSTANCE M WITH N <- K
          |Test == <<B!2, A(1)!1, I!Pair!1, I!Pair!2>>
          |====""",
    )("""A(x) == <<x, 2>>
        |B == 1 = 1 /\ 2 = 2
        |K == 3
        |I_i_K == {}
        |I_i_Pair == <<K, I_i_K>>
        |Test == <<2 = 2, LET Subexpression(x) == x IN Subexpression(1), K, LET Instance_M_i_K == {} IN Instance_M_i_K>>""")
  }

  test("the name of a subexpression refers to the operators of the instantiated module") {
    assertFlat(
        """---- MODULE M ----
          |K == 1
          |LOCAL L == 2
          |A == <<K, L>>
          |====""",
        """---- MODULE Root ----
          |K == 7
          |I == INSTANCE M
          |Test == <<I!A!1, I!A!2>>
          |====""",
    )("""K == 7
        |I_i_K == 1
        |I_i_A == <<I_i_K, LET L == 2 IN L>>
        |Test == <<LET Instance_M_i_K == 1 IN Instance_M_i_K, LET L == 2 IN L>>""")
  }

  test("the annotation of a LOCAL operator") {
    val flat = flatten(
        """---- MODULE M ----
          |(*
          |   @pure
          |   @type("Int => Int")
          |*)
          |LOCAL Inc(x) == x
          |A(n) == Inc(n)
          |====""",
        "---- MODULE Root ----\nEXTENDS M\n====",
    )
    flat.operDeclarations.head.body match {
      case LetInEx(_, inc) => assert(annotationStore(inc.ID).map(_.name) == List("pure", "type"))
      case ex              => fail(s"Unexpected body: $ex")
    }
  }

  private def typeOf(decl: TlaOperDecl): Option[String] =
    findAnnotation(annotationStore, decl.ID, "type").map(_.args).collect { case Seq(AnnotationStr(text)) => text }

  /** Flatten the last module and compare its text with the expected one. */
  private def assertFlat(modules: String*)(expected: String): TlaModule = {
    val flat = flatten(modules: _*)
    expectSourceInfoInDefs(flat)
    val buffer = new StringWriter
    val writer = new PrintWriter(buffer)
    new PrettyWriter(writer, TextLayout()).write(flat)
    writer.flush()
    val text = buffer.toString.linesIterator.filterNot(l => l.startsWith("----") || l.startsWith("====")).mkString("\n")
    withClue(text) {
      assert(withoutSpaces(text) == withoutSpaces(expected.stripMargin))
    }
    flat
  }

  private def flatten(modules: String*): TlaModule = {
    val sources = modules.map(text => Source.fromString(text.stripMargin))
    val (rootName, flatModules) = sanyImporter.loadFromSource(sources.last, sources.init)
    flatModules(rootName)
  }

  private def withoutSpaces(text: String): String = text.replaceAll("\\s+", "")
}
