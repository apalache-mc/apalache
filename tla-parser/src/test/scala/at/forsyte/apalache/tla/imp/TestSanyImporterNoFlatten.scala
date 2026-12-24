package at.forsyte.apalache.tla.imp

import at.forsyte.apalache.tla.lir._
import at.forsyte.apalache.tla.lir.oper.TlaOper
import at.forsyte.apalache.tla.lir.UntypedPredefs._
import org.junit.runner.RunWith
import org.scalatestplus.junit.JUnitRunner

import scala.io.Source

/**
 * Tests for the unflattened translation of modules, which keeps EXTENDS and INSTANCE, as in `parse --no-flatten`.
 */
@RunWith(classOf[JUnitRunner])
class TestSanyImporterNoFlatten extends SanyImporterTestBase {
  private def load(root: String, aux: String*): (String, Map[String, TlaModule]) = {
    new SanyImporter(sourceStore, annotationStore, flatten = false)
      .loadFromSource(Source.fromString(root), aux.map(Source.fromString))
  }

  private def kindsAndNames(module: TlaModule): Seq[String] =
    module.declarations.map {
      case d: TlaConstDecl    => s"CONSTANT ${d.name}"
      case d: TlaVarDecl      => s"VARIABLE ${d.name}"
      case d: TlaOperDecl     => s"${d.name} =="
      case d: TlaAssumeDecl   => s"ASSUME ${d.definedName.getOrElse("")}"
      case d: TlaInstanceDecl => s"${d.definedName.getOrElse("")} == INSTANCE ${d.moduleName}"
      case d                  => d.toString
    }

  private val channel =
    """---- MODULE Channel ----
      |EXTENDS Naturals
      |CONSTANT Data
      |VARIABLE chan
      |Send(d) == chan' = d
      |Init == chan = 0
      |================================
      |""".stripMargin

  test("EXTENDS keeps only the module's own declarations") {
    val base =
      """---- MODULE Base ----
        |EXTENDS Naturals
        |CONSTANT N
        |VARIABLE x
        |Inc == x' = x + N
        |ASSUME BaseAssume == N > 0
        |================================
        |""".stripMargin
    val root =
      """---- MODULE Root ----
        |EXTENDS Base
        |VARIABLE y
        |Both == Inc /\ y' = y
        |ASSUME N < 10
        |================================
        |""".stripMargin
    val (rootName, modules) = load(root, base)
    rootName shouldBe "Root"
    val rootMod = modules("Root")
    // only the direct EXTENDS, not Naturals, which Base extends
    rootMod.extendsModules shouldBe Seq("Base")
    kindsAndNames(rootMod) shouldBe Seq("VARIABLE y", "Both ==", "ASSUME ")
    expectSourceInfoInDefs(rootMod)
    // the body refers to the operator of the extended module by its name
    rootMod.operDeclarations.head.body match {
      case OperEx(_, OperEx(TlaOper.apply, NameEx("Inc")), _) => ()
      case b                                                  => fail(s"Unexpected body: $b")
    }
    kindsAndNames(modules("Base")) shouldBe Seq("CONSTANT N", "VARIABLE x", "Inc ==", "ASSUME BaseAssume")
  }

  test("named INSTANCE becomes an instance declaration") {
    val root =
      """---- MODULE Fifo ----
        |EXTENDS Naturals
        |VARIABLES chan, out
        |Message == {1, 2}
        |InChan == INSTANCE Channel WITH Data <- Message
        |OutChan == INSTANCE Channel WITH Data <- Message, chan <- out
        |Next == InChan!Send(1) /\ OutChan!Init
        |================================
        |""".stripMargin
    val (_, modules) = load(root, channel)
    val fifo = modules("Fifo")
    kindsAndNames(fifo) shouldBe Seq(
        "VARIABLE chan",
        "VARIABLE out",
        "Message ==",
        "InChan == INSTANCE Channel",
        "OutChan == INSTANCE Channel",
        "Next ==",
    )
    expectSourceInfoInDefs(fifo)
    val inChan = fifo.declarations.collectFirst { case d: TlaInstanceDecl if d.name == "InChan" => d }.get
    inChan.isLocal shouldBe false
    inChan.formalParams shouldBe Nil
    // SANY adds the implicit substitution chan <- chan
    inChan.substitutions.toMap shouldBe Map(
        "Data" -> OperEx(TlaOper.apply, NameEx("Message")),
        "chan" -> NameEx("chan"),
    )
    val outChan = fifo.declarations.collectFirst { case d: TlaInstanceDecl if d.name == "OutChan" => d }.get
    outChan.substitutions.toMap.apply("chan") shouldBe NameEx("out")
    // the operators refer to the instantiated operators by their names
    fifo.operDeclarations.find(_.name == "Next").get.body match {
      case OperEx(_, OperEx(TlaOper.apply, NameEx("InChan!Send"), _), OperEx(TlaOper.apply, NameEx("OutChan!Init"))) =>
        ()
      case b => fail(s"Unexpected body: $b")
    }
    // the instantiated module is translated on its own, without substitutions
    kindsAndNames(modules("Channel")) shouldBe Seq("CONSTANT Data", "VARIABLE chan", "Send ==", "Init ==")
    modules("Channel").extendsModules shouldBe Seq("Naturals")
  }

  test("unnamed, LOCAL and parameterized INSTANCE") {
    val root =
      """---- MODULE Root ----
        |EXTENDS Naturals
        |VARIABLE v
        |LOCAL INSTANCE Channel WITH Data <- {1}, chan <- v
        |Ch(w) == INSTANCE Channel WITH Data <- {2}, chan <- w
        |A == Init /\ Ch(v)!Init
        |================================
        |""".stripMargin
    val (_, modules) = load(root, channel)
    val rootMod = modules("Root")
    kindsAndNames(rootMod) shouldBe Seq("VARIABLE v", " == INSTANCE Channel", "Ch == INSTANCE Channel", "A ==")
    val instances = rootMod.declarations.collect { case d: TlaInstanceDecl => d }
    instances.head.definedName shouldBe None
    instances.head.isLocal shouldBe true
    instances(1).formalParams shouldBe List(OperParam("w"))
    instances(1).substitutions.toMap.apply("chan") shouldBe NameEx("w")
    instances(1).isLocal shouldBe false
  }

  test("the standard modules are not rewired") {
    val root =
      """---- MODULE Root ----
        |EXTENDS Sequences
        |VARIABLE s
        |Init == s = <<>>
        |================================
        |""".stripMargin
    val (_, modules) = load(root)
    // the original Sequences instantiates Naturals, whereas Apalache's version instantiates __apalache_folds
    modules.keySet.filter(_.startsWith("__")) shouldBe empty
    modules("Sequences").declarations.collect { case d: TlaInstanceDecl => d.moduleName } shouldBe Seq("Naturals")
    // the built-in operators are still recognized
    modules("Sequences").declarations.map(_.name) should not contain "Len"
    // the flattening parser rewires Sequences
    val (_, flatModules) = sanyImporter.loadFromSource(Source.fromString(root))
    flatModules.keySet should contain("__apalache_folds")
  }

  test("legal bound-name collisions are accepted without flattening") {
    val lib =
      """---- MODULE Lib ----
        |EXTENDS Integers
        |F(S) == LET x == CHOOSE y \in S: TRUE IN x
        |================================
        |""".stripMargin
    val root =
      """---- MODULE A ----
        |EXTENDS Lib
        |VARIABLE x
        |Init == x = F({1})
        |Next == UNCHANGED x
        |================================
        |""".stripMargin

    val (_, modules) = load(root, lib)
    kindsAndNames(modules("A")) shouldBe Seq("VARIABLE x", "Init ==", "Next ==")
    expectSourceInfoInDefs(modules("Lib"))
  }

  test("passing a constant operator as an argument") {
    val root =
      """---- MODULE D ----
        |CONSTANT Init0(_)
        |VARIABLE x
        |Apply(Op(_), y) == Op(y)
        |Init == Apply(Init0, x)
        |================================
        |""".stripMargin

    val (_, modules) = load(root)
    val init = modules("D").operDeclarations.find(_.name == "Init").getOrElse(fail("Init not found"))
    init.body shouldBe OperEx(TlaOper.apply, NameEx("Apply"), NameEx("Init0"), NameEx("x"))
  }

  test("passing a constant operator through INSTANCE") {
    val a =
      """---- MODULE A ----
        |CONSTANT Init0(_)
        |VARIABLE x
        |Init == Init0(x)
        |================================
        |""".stripMargin
    val root =
      """---- MODULE B ----
        |CONSTANT Init0(_)
        |VARIABLE x
        |I == INSTANCE A
        |Init == I!Init
        |================================
        |""".stripMargin

    val (_, modules) = load(root, a)
    val instance = modules("B").declarations
      .collectFirst { case d: TlaInstanceDecl if d.name == "I" => d }
      .getOrElse(fail("I not found"))
    instance.substitutions.toMap.apply("Init0") shouldBe NameEx("Init0")
    instance.substitutions.toMap.apply("x") shouldBe NameEx("x")
    val init = modules("A").operDeclarations.find(_.name == "Init").getOrElse(fail("A!Init not found"))
    init.body shouldBe OperEx(TlaOper.apply, NameEx("Init0"), NameEx("x"))
  }

  test("passing a constant operator through nested INSTANCEs") {
    val a =
      """---- MODULE A ----
        |CONSTANT Init0(_)
        |VARIABLE x
        |Init == Init0(x)
        |================================
        |""".stripMargin
    val b =
      """---- MODULE B ----
        |CONSTANT Init1(_)
        |VARIABLE y
        |I == INSTANCE A WITH Init0 <- Init1, x <- y
        |Init == I!Init
        |================================
        |""".stripMargin
    val root =
      """---- MODULE C ----
        |CONSTANT Init2(_)
        |VARIABLE z
        |J == INSTANCE B WITH Init1 <- Init2, y <- z
        |Init == J!Init
        |================================
        |""".stripMargin

    val (_, modules) = load(root, a, b)
    val inner = modules("B").declarations
      .collectFirst { case d: TlaInstanceDecl if d.name == "I" => d }
      .getOrElse(fail("I not found"))
    inner.substitutions.toMap.apply("Init0") shouldBe NameEx("Init1")
    inner.substitutions.toMap.apply("x") shouldBe NameEx("y")
    val outer = modules("C").declarations
      .collectFirst { case d: TlaInstanceDecl if d.name == "J" => d }
      .getOrElse(fail("J not found"))
    outer.substitutions.toMap.apply("Init1") shouldBe NameEx("Init2")
    outer.substitutions.toMap.apply("y") shouldBe NameEx("z")
  }

  test("inner modules are rejected") {
    val root =
      """---- MODULE Root ----
        |---- MODULE Inner ----
        |A == 1
        |================================
        |I == INSTANCE Inner
        |================================
        |""".stripMargin
    assertThrows[SanyImporterException](load(root))
  }

  test("flattening is the default") {
    val root =
      """---- MODULE Fifo ----
        |VARIABLE chan
        |InChan == INSTANCE Channel WITH Data <- {1}
        |Next == InChan!Send(1)
        |================================
        |""".stripMargin
    val (_, modules) = sanyImporter.loadFromSource(Source.fromString(root), Seq(Source.fromString(channel)))
    val fifo = modules("Fifo")
    fifo.extendsModules shouldBe empty
    fifo.declarations.collect { case d: TlaInstanceDecl => d } shouldBe empty
    (fifo.operDeclarations.map(_.name) should contain).allOf("InChan!Send", "InChan!Init", "Next")
  }
}
