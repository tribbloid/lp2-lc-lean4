package Example

import scala.annotation.unchecked.uncheckedVariance
import scala.compiletime.testing.typeChecks

/*
  Non-function-argument (and extended parameter-binding) cases in Scala 3 where a stable term
  identifier `x` is bound from a contravariant type parameter `-Z` and a covariant getter `y: x.A`
  depends on `x`.

  Baseline (function argument):
  - `{ def apply(x: Z): x.A }` and `trait F[-Z <: HasA] { def apply(x: Z): x.A }` accept `-Z`.
  - By contrast, the monomorphic arrow `(x: Z) => x.A` desugars to
    `(Z => Z#A) { def apply(x: Z): x.A }`, placing `Z` in the covariant return slot `Z#A`
    and failing `-Z` variance checking.

  Cases progress from simpler callable parameter forms to more expressive type-system features,
  followed by qualified caveat cases.
 */
object __ContravariantDepBinders {

  trait HasA {
    type A
  }

  trait HasInt extends HasA {
    type A = Int
  }

  trait HasStr extends HasA {
    type A = String
  }

  trait Pair[+X <: HasA] {
    val x: X
    val y: x.A
  }

  type StructPair[+X <: HasA] = {
    val x: X
    val y: x.A
  }

  // Baseline quirk: Scala 3's monomorphic dependent function arrow `=>` rejects `-Z`.
  val depFnArrowRejectsContra: false = typeChecks("type F[-Z <: HasA] = (x: Z) => x.A")

  // ---------------------------------------------------------------------------
  // 1. Extended callable / method parameter binders (all desugar to method parameters)
  // ---------------------------------------------------------------------------

  // Named trait methods (returning a getter record, setter `prop_=`, or `inline def`) and structural method.
  object NamedMethod {

    trait MethodDep[-Z <: HasA] {
      def get(x: Z): { val y: x.A }
      def prop: Any
      def prop_=(x: Z): x.A
      inline def inlineY(x: Z): x.A = ???
    }

    type StructMethod[-Z <: HasA] = { def get(x: Z): x.A }

    def readSetter(m: MethodDep[HasA], h: HasInt): h.A = {
      val m2: MethodDep[HasInt] = m
      m2.prop = h
    }

    def narrowStruct(s: StructMethod[HasA]): StructMethod[HasInt] = s
  }

  // Contextual `using` parameter: called as a zero-argument getter `u2.y` when a `given Z` is in scope.
  object UsingMethod {

    trait UsingDep[-Z <: HasA] {
      def y(
          using
          x: Z
      ): x.A
    }

    type StructUsing[-Z <: HasA] = {
      def y(
          using
          x: Z
      ): x.A
    }

    def read(u: UsingDep[HasA])(
        using
        h: HasInt
    ): h.A = {
      val u2: UsingDep[HasInt] = u
      u2.y
    }

    def narrowStruct(s: StructUsing[HasA]): StructUsing[HasInt] = s

    // Just like `=>`, the monomorphic dependent context-function arrow `?=>` rejects `-Z`.
    val depCtxFnArrowRejectsContra: false = typeChecks("type F[-Z <: HasA] = (x: Z) ?=> x.A")
  }

  // Conditional `given` definition whose result type depends on its `using` parameter.
  object ConditionalGiven {

    trait GivenDep[-Z <: HasA] {
      given y(
          using
          x: Z
      ): x.A
    }

    def read(g: GivenDep[HasA])(
        using
        h: HasInt
    ): h.A = {
      val g2: GivenDep[HasInt] = g
      import g2.given
      summon[h.A]
    }
  }

  // Extension method receiver: called with getter syntax `h.y`.
  object ExtensionReceiver {

    trait ExtDep[-Z <: HasA] {
      type In >: Z

      extension (x: Z) {
        // type In >: Z // Not supported, but it should

        def y: x.A
      }

      // equivalent to (to guarantee purity, this constructor should be cached)
      abstract class __ext[+X <: Z](val x: X) {
        type Out = x.A
        def y: Out
      }
    }

    def read(e: ExtDep[HasA], h: HasInt): h.A = {
      val e2: ExtDep[HasInt] = e
      import e2.*
      h.y
    }
  }

  // Extractor `unapply`: binds `x: Z` as the pattern scrutinee and exposes `y: x.A` via extraction.
  object UnapplyExtractor {

    trait ExtractorDep[-Z <: HasA] {
      def unapply(x: Z): Some[x.A]
    }

    def read(ext: ExtractorDep[HasA], h: HasInt): h.A = {
      val ext2: ExtractorDep[HasInt] = ext
      val ext2(y) = h
      y
    }
  }

  // Polymorphic dependent function arrow: unlike monomorphic `(x: Z) => x.A`, accepts `-Z` via `[X <: Z]`.
  object PolyDepFnArrow {

    type PolyDepFn[-Z <: HasA] = [X <: Z] => (x: X) => x.A

    def read(f: PolyDepFn[HasA], h: HasInt): h.A = {
      val f2: PolyDepFn[HasInt] = f
      f2[h.type](h)
    }
  }

  // Higher-kinded named context bound `[E: Z as x]` (desugars to a `using x: Z[E]` parameter).
  object NamedContextBound {

    trait HasA1[E] {
      type A
    }

    trait HasInt1[E] extends HasA1[E] {
      type A = Int
    }

    trait NamedCtxDep[-Z[E] <: HasA1[E]] {
      def y[E: Z as x]: x.A
    }

    def read[E](n: NamedCtxDep[HasA1])(
        using
        h: HasInt1[E]
    ): h.A = {
      val n2: NamedCtxDep[HasInt1] = n
      n2.y[E]
    }
  }

  // ---------------------------------------------------------------------------
  // 2. Non-parameter binder: self-type annotation (`self: Z =>`)
  // ---------------------------------------------------------------------------

  /*
    Self-types on a `trait` or `class` bind the receiver `self: Z` without any function or method
    argument, allowing a public `val y: self.A` getter. Two Scala 3 caveats apply:
    1. Self-types are exempt from variance checking (so `+Z` also compiles; see `SelfCo`).
    2. `self: Z` is not publicly inherited: external access `s.y` requires `s: SelfBare[Z] & Z`
       (or extending `HasA`, which exposes only abstract `s.A` rather than `Z`'s refinement).
   */
  object SelfType {

    trait SelfBare[-Z <: HasA] { self: Z =>
      val y: self.A
    }

    trait SelfExtends[-Z <: HasA] extends HasA { self: Z =>
      val y: self.A
    }

    trait OuterWithNestedSelf[-Z <: HasA] {
      trait Inner { self: Z =>
        val y: self.A
      }
    }

    // `export self.v` is rejected because `v` is already a member of the trait; exporting from a
    // nested member `self.x.v` generates a public forwarder `y`.
    trait HasVal extends HasA {
      val v: A
    }

    trait Holder {
      val x: HasVal
    }

    trait IntHolder extends Holder {
      val x: HasVal & HasInt
    }

    trait SelfExport[-Z <: Holder] { self: Z =>
      export self.x.v as y
    }

    def readWithIntersection(s: SelfBare[HasA] & HasInt): Int = {
      val s2: SelfBare[HasInt] & HasInt = s
      s2.y
    }

    def readAbstract(s: SelfExtends[HasA]): s.A = {
      val s2: SelfExtends[HasInt] & s.type = s
      s2.y
    }

    def readNested(o: OuterWithNestedSelf[HasA])(s: o.Inner & HasInt): Int = s.y

    def readExport(s: SelfExport[Holder] & IntHolder): Int = {
      val s2: SelfExport[IntHolder] & IntHolder = s
      s2.y
    }

    // Caveat 1: self-types are variance-exempt (`+Z` compiles directly).
    trait SelfCo[+Z <: HasA] { self: Z =>
      val y: self.A
    }

    // Caveat 2: calling `s.y` on `SelfBare[HasInt]` without `& HasInt` fails.
    val bareExternalReadRejected: false = typeChecks("def bad(s: SelfBare[HasInt]) = s.y")
  }

  // ---------------------------------------------------------------------------
  // 3. Upper-bounded type-parameter encodings (`[X <: Z]`)
  //    `-Z` is strictly contravariant as a type-parameter upper bound (`+Z` rejected).
  //    The term `x: X` (conforming to `Z`; equal to `h` when `X = h.type`) is introduced as a
  //    covariant `val` member, constructor `val`, or synthesized `ValueOf[X]` witness.
  // ---------------------------------------------------------------------------

  // Nested class constructor `val x: X` bounded by `[+X <: Z]`.
  object NestedClassTypeParam {

    trait Outer[-Z <: HasA] {
      class Inner[+X <: Z](val x: X) {
        val y: x.A = ???
      }
    }

    def read(o: Outer[HasA], h: HasInt): h.A = {
      val o2: Outer[HasInt] = o
      val in: o2.Inner[h.type] = new o2.Inner[h.type](h)
      in.y
    }
  }

  // Nested trait with abstract `val x: X` bounded by `[+X <: Z]` (no value parameters).
  object NestedTraitTypeParam {

    trait Outer[-Z <: HasA] {
      trait Inner[+X <: Z] {
        val x: X
        val y: x.A
      }
    }

    def narrow(o: Outer[HasA]): Outer[HasInt] = o

    def read(o: Outer[HasInt], h: HasInt)(in: o.Inner[h.type]): h.A = in.y

    // Strictly contravariant: `+Z` is rejected in an `[X <: Z]` upper bound.
    val covariantRejected: false = typeChecks(
      "trait OuterCo[+Z <: HasA] { trait Inner[+X <: Z] { val x: X; val y: x.A } }"
    )
  }

  // Parameterized upper-bounded abstract/opaque type member (no methods or functions).
  object ParamTypeMember {

    trait Outer[-Z <: HasA] {
      type Box[X <: Z] <: Pair[X]
      opaque type OpaqueBox[X <: Z] <: Pair[X] = Pair[X]
    }

    type Struct[-Z <: HasA] = {
      type Box[X <: Z] <: StructPair[X]
    }

    def narrow(o: Outer[HasA]): Outer[HasInt] = o
    def narrowStruct(s: Struct[HasA]): Struct[HasInt] = s

    def read(o: Outer[HasInt], h: HasInt)(b: o.Box[h.type]): h.A = b.y

    // Exact non-opaque type alias `=` is invariant and rejected; `<:` (or `opaque type ... <:`) is required.
    val exactAliasRejected: false = typeChecks("trait OuterBad[-Z <: HasA] { type Box[X <: Z] = Pair[X] }")
  }

  // Pure type-level lambda with upper bound `[X <: Z]` (no methods or functions).
  object TypeLambdaUpperBound {

    type TL[-Z <: HasA] = [X <: Z] =>> Pair[X]

    type StructTL[-Z <: HasA] = [X <: Z] =>> StructPair[X]

    trait HigherBox[+F[_ <: HasInt]]

    def narrow(b: HigherBox[TL[HasA]]): HigherBox[TL[HasInt]] = b

    def read(h: HasInt)(p: TL[HasInt][h.type]): h.A = p.y
  }

  // Inhabited singleton `[X <: Z]` bridged to stable term path `v.value: X` via compiler-synthesized `ValueOf[X]`.
  object SingletonValueOf {

    trait Outer[-Z <: HasA] {
      def y[X <: Z](
          using
          v: ValueOf[X]
      ): v.value.A
    }

    type PolyDepCtxFn[-Z <: HasA] = [X <: Z] => (v: ValueOf[X]) ?=> v.value.A

    def read(o: Outer[HasA], h: HasInt): h.A = {
      val o2: Outer[HasInt] = o
      o2.y[h.type]
    }

    def readPolyCtxFn(f: PolyDepCtxFn[HasA], h: HasInt): h.A = {
      val f2: PolyDepCtxFn[HasInt] = f
      f2[h.type]
    }
  }

  /*
    Zero-term-argument polymorphic method / polymorphic function `[X <: Z]`:
    type-valid and strictly contravariant in `Z`, but vacuously uninhabited for arbitrary `X <: Z`
    (such as `X = Nothing`) because producing `Pair[X]` requires a value `x: X` with no term input.
    Contrast with `SingletonValueOf.PolyDepCtxFn`, which is inhabited via synthesized `ValueOf[X]`.
   */
  object PolyZeroTermArgs {

    trait Outer[-Z <: HasA] {
      def get[X <: Z]: Pair[X]
    }

    type PolyFn[-Z <: HasA] = [X <: Z] => () => Pair[X]

    def read(o: Outer[HasA], h: HasInt): h.A = {
      val o2: Outer[HasInt] = o
      o2.get[h.type].y
    }

    def readPolyFn(f: PolyFn[HasA], h: HasInt): h.A = {
      val f2: PolyFn[HasInt] = f
      f2[h.type]().y
    }
  }

  // ---------------------------------------------------------------------------
  // 4. Qualified / caveat cases (fail strict variance, visibility, `x: Z`, or soundness)
  // ---------------------------------------------------------------------------

  /*
    Object-private constructor parameters, trait parameters, and `private val` members:
    1. Exempt from variance checking (`+Z` compiles directly; see `CtorCo`).
    2. `y: x.A` cannot be exposed by any non-private getter (`val`, `def`, `protected`, or type alias).
   */
  object ObjectPrivateBinding {

    class CtorPrivate[-Z <: HasA](x: Z) {
      private val y: x.A = ???
    }

    trait TraitParamPrivate[-Z <: HasA](x: Z) {
      private val y: x.A = ???
    }

    trait FieldPrivate[-Z <: HasA] {
      private val x: Z = ???
      private val y: x.A = ???
    }

    // Caveat 1: object-private bindings are variance-exempt (`+Z` compiles directly).
    class CtorCo[+Z <: HasA](x: Z) {
      private val y: x.A = ???
    }

    // Caveat 2: exposing `y: x.A` as a non-private getter is rejected.
    val publicGetterRejected: false = typeChecks("class CtorBad[-Z <: HasA](x: Z) { val y: x.A = ??? }")
  }

  /*
    Lower-bounded abstract/opaque type member and contravariant GADT `enum`:
    `-Z` is strictly contravariant (`+Z` rejected) and `y: x.A` is a public covariant getter,
    but `x` is typed at a SUPERTYPE of `Z` (`Z <: In` / `Z <: t`), NOT `x: Z`.
   */
  object LowerBoundedSupertype {

    trait Lower[-Z <: HasA] {
      type In >: Z <: HasA
      val x: In
      val y: x.A
    }

    trait OpaqueLower[-Z <: HasA] {
      opaque type In >: Z <: HasA = HasA
      val x: In = new HasStr {}
      val y: x.A = ???
    }

    enum ContravariantGadt[-Z <: HasA] {
      case Box[X <: HasA](val x: X)(val y: x.A) extends ContravariantGadt[X]
    }

    def narrow(l: Lower[HasA]): Lower[HasInt] = l
    def narrowGadt(e: ContravariantGadt[HasA]): ContravariantGadt[HasInt] = e

    // Proof that `x` is NOT bound by `x: Z`: `Lower[HasInt]` can hold a `HasStr` with `y: String`.
    object NotBoundByZ extends Lower[HasInt] {
      type In = HasA
      val x: HasStr = new HasStr {}
      val y: x.A = "not an Int"
    }

    def inspectGadt(e: ContravariantGadt[HasInt]): Any = e match {
      case b: ContravariantGadt.Box[t] =>
        val _: HasInt <:< t = summon[HasInt <:< t]
        val y: b.x.A = b.y
        y
    }

    val covariantLowerRejected: false = typeChecks(
      "trait LowerCo[+Z <: HasA] { type In >: Z <: HasA; val x: In; val y: x.A }"
    )

    val gadtSubtypeRejected: false = typeChecks("""
      def bad(e: ContravariantGadt[HasInt]): Unit = e match {
        case _: ContravariantGadt.Box[t] => summon[t <:< HasInt]
      }
    """)
  }

  /*
    Unsound escape hatch: `@uncheckedVariance` bypasses the variance checker to allow a public
    `val x: Z` directly on `-Z`, breaking soundness (narrowing `HasA` to `HasInt` types a `String` as `Int`).
   */
  object UncheckedVarianceEscapeHatch {

    trait Unsound[-Z <: HasA] {
      val x: Z @uncheckedVariance
      val y: x.A
    }

    def unsoundInt: Unsound[HasInt] = new Unsound[HasA] {
      val x: HasStr = new HasStr {}
      val y: x.A = "not an Int"
    }

    // Compiles, though evaluating `badRead` produces a `String` at static type `Int`.
    def badRead: Int = unsoundInt.y
  }
}
