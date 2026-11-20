package Example

import scala.compiletime.testing.typeChecks

/*
  Non-function-argument (and extended parameter-binding) cases in Scala 3 where a stable term
  identifier `x` is bound from a contravariant type parameter `-Z` and a covariant getter `y: x.A`
  depends on `x`.

  Baseline (function argument):
  - `{ def apply(x: Z): x.A }` and `trait F[-Z <: HasA] { def apply(x: Z): x.A }` accept `-Z`.
  - By contrast, the arrow shorthand `(x: Z) => x.A` desugars to `(Z => Z#A) { def apply(x: Z): x.A }`,
    placing `Z` in the covariant return slot `Z#A` and failing `-Z` variance checking.

  Cases are ordered from callable parameter variants to non-parameter binders (self-types and
  upper-bounded type-parameter encodings), followed by qualified caveat cases.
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

  def checkContra[F[-_ <: HasA]]: F[HasA] <:< F[HasInt] = summon[F[HasA] <:< F[HasInt]]

  // Baseline quirk: Scala 3's dependent function arrow `=>` rejects `-Z`.
  val depFnArrowRejectsContra: false = typeChecks("""
    import Example.__ContravariantDepBinders.HasA
    type F[-Z <: HasA] = (x: Z) => x.A
  """)

  // ---------------------------------------------------------------------------
  // 1. Extended callable / method parameter binders (all desugar to method parameters)
  // ---------------------------------------------------------------------------

  // Named method, structural method returning a getter record, setter method, and inline method.
  object NamedMethod {

    trait MethodDep[-Z <: HasA] {
      def get(x: Z): { val y: x.A }
      def prop_=(x: Z): x.A
      inline def inlineY(x: Z): x.A = ???
    }

    type StructMethod[-Z <: HasA] = { def get(x: Z): x.A }

    def sub = checkContra[MethodDep]
    def subStruct = checkContra[StructMethod]
  }

  // Contextual `using` parameter: called as a zero-argument getter `u.y` when a `given Z` is in scope.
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

    def sub = checkContra[UsingDep]
    def subStruct = checkContra[StructUsing]

    def read(u: UsingDep[HasA])(
        using
        h: HasInt
    ): h.A = {
      val u2: UsingDep[HasInt] = u
      u2.y
    }

    // Just like `=>`, the dependent context-function arrow `?=>` rejects `-Z`.
    val depCtxFnArrowRejectsContra: false = typeChecks("""
      import Example.__ContravariantDepBinders.HasA
      type F[-Z <: HasA] = (x: Z) ?=> x.A
    """)
  }

  // Conditional `given` definition whose result type depends on its `using` parameter.
  object ConditionalGiven {

    trait GivenDep[-Z <: HasA] {
      given y(
          using
          x: Z
      ): x.A
    }

    def sub = checkContra[GivenDep]

    def read(g: GivenDep[HasA])(
        using
        h: HasInt
    ): h.A = {
      val g2: GivenDep[HasInt] = g
      import g2.given
      summon[h.A]
    }
  }

  // Named context bound `[E: Z as x]` (desugars to a `using x: Z[E]` parameter).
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

    def sub: NamedCtxDep[HasA1] <:< NamedCtxDep[HasInt1] = summon

    def read[E](n: NamedCtxDep[HasA1])(
        using
        h: HasInt1[E]
    ): h.A = {
      val n2: NamedCtxDep[HasInt1] = n
      n2.y[E]
    }
  }

  // Extension method receiver: called with getter syntax `h.y`.
  object ExtensionReceiver {

    trait ExtDep[-Z <: HasA] {
      extension (x: Z) def y: x.A
    }

    def sub = checkContra[ExtDep]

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

    def sub = checkContra[ExtractorDep]

    def read(ext: ExtractorDep[HasA], h: HasInt): h.A = {
      val ext2: ExtractorDep[HasInt] = ext
      val ext2(y) = h
      y
    }
  }

  // ---------------------------------------------------------------------------
  // 2. Non-parameter binder: self-type annotation (`self: Z =>`)
  // ---------------------------------------------------------------------------

  /*
    Self-types bind the receiver `self: Z` without any function or method argument, allowing a public
    `val y: self.A` getter. Two Scala 3 caveats apply:
    1. Self-types are exempt from variance checking (so `+Z` also compiles).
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

    class ClassSelf[-Z <: HasA] { self: Z =>
      val y: self.A = ???
    }

    trait OuterWithNestedSelf[-Z <: HasA] {
      trait Inner { self: Z =>
        val y: self.A
      }
    }

    trait HasVal extends HasA {
      val v: A
    }

    trait Holder {
      val x: HasVal
    }

    trait SelfExport[-Z <: Holder] { self: Z =>
      export self.x.v as y
    }

    def subBare = checkContra[SelfBare]
    def subExtends = checkContra[SelfExtends]

    def readWithIntersection(s: SelfBare[HasInt] & HasInt): Int = s.y
    def readAbstract(s: SelfExtends[HasInt]): s.A = s.y

    // Caveat 1: self-types are variance-exempt (`+Z` is also accepted).
    val covariantSelfAccepted: true = typeChecks("""
      import Example.__ContravariantDepBinders.HasA
      trait SelfCo[+Z <: HasA] { self: Z => val y: self.A }
    """)

    // Caveat 2: calling `s.y` on `SelfBare[HasInt]` without `& HasInt` fails.
    val bareExternalReadRejected: false = typeChecks("""
      import Example.__ContravariantDepBinders.{HasInt, SelfType}
      def bad(s: SelfType.SelfBare[HasInt]) = s.y
    """)
  }

  // ---------------------------------------------------------------------------
  // 3. Non-parameter binders via upper-bounded type parameters (`[X <: Z]`)
  //    `-Z` is strictly contravariant (`+Z` rejected), `x: X` conforms to `Z`,
  //    `val y: x.A` is a public covariant getter, and `X = h.type` yields `y: h.A`.
  // ---------------------------------------------------------------------------

  // Nested class constructor `val x: X` bounded by `[+X <: Z]`.
  object NestedClassTypeParam {

    trait Outer[-Z <: HasA] {
      class Inner[+X <: Z](val x: X) {
        val y: x.A = ???
      }
    }

    def sub = checkContra[Outer]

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

    def sub = checkContra[Outer]

    def read(o: Outer[HasInt], h: HasInt)(in: o.Inner[h.type]): h.A = in.y

    // Strictly contravariant: `+Z` is rejected by variance checking.
    val covariantRejected: false = typeChecks("""
      import Example.__ContravariantDepBinders.HasA
      trait Outer[+Z <: HasA] {
        trait Inner[+X <: Z] { val x: X; val y: x.A }
      }
    """)
  }

  // Parameterized upper-bounded abstract type member (no methods or functions).
  object ParamTypeMember {

    trait Outer[-Z <: HasA] {
      type Box[X <: Z] <: Pair[X]
    }

    type Struct[-Z <: HasA] = {
      type Box[X <: Z] <: { val x: X; val y: x.A }
    }

    def sub = checkContra[Outer]
    def subStruct = checkContra[Struct]

    def read(o: Outer[HasInt], h: HasInt)(b: o.Box[h.type]): h.A = b.y

    // Exact type alias `=` is invariant and rejected; upper bound `<:` is required.
    val exactAliasRejected: false = typeChecks("""
      import Example.__ContravariantDepBinders.{HasA, Pair}
      trait Outer[-Z <: HasA] { type Box[X <: Z] = Pair[X] }
    """)
  }

  // Pure type-level lambda with upper bound `[X <: Z]` (no methods or functions).
  object TypeLambdaUpperBound {

    type TL[-Z <: HasA] = [X <: Z] =>> Pair[X]

    type StructTL[-Z <: HasA] = [X <: Z] =>> { val x: X; val y: x.A }

    trait HigherBox[+F[_ <: HasInt]]

    def sub: HigherBox[TL[HasA]] <:< HigherBox[TL[HasInt]] = summon

    def read(h: HasInt)(p: TL[HasInt][h.type]): h.A = p.y

    // Strictly contravariant: `+Z` is rejected by variance checking.
    val covariantRejected: false = typeChecks("""
      import Example.__ContravariantDepBinders.{HasA, Pair}
      type TL[+Z <: HasA] = [X <: Z] =>> Pair[X]
    """)
  }

  // Polymorphic method / polymorphic function taking only a type argument `[X <: Z]` (zero `x: Z` value args).
  object PolyMethodAndFn {

    trait Outer[-Z <: HasA] {
      def get[X <: Z]: Pair[X]
    }

    type PolyFn[-Z <: HasA] = [X <: Z] => () => Pair[X]

    def sub = checkContra[Outer]
    def subPolyFn = checkContra[PolyFn]

    def read(o: Outer[HasA], h: HasInt): h.A = {
      val o2: Outer[HasInt] = o
      o2.get[h.type].y
    }

    def readPolyFn(f: PolyFn[HasA], h: HasInt): h.A = {
      val f2: PolyFn[HasInt] = f
      f2[h.type]().y
    }
  }

  // Singleton type parameter `[X <: Z]` bridged to a stable term path `v.value: X` via `ValueOf[X]`.
  object SingletonValueOf {

    trait Outer[-Z <: HasA] {
      def y[X <: Z](
          using
          v: ValueOf[X]
      ): v.value.A
    }

    def sub = checkContra[Outer]

    def read(o: Outer[HasA])(
        using
        h: HasInt,
        v: ValueOf[h.type]
    ): h.A = {
      val o2: Outer[HasInt] = o
      o2.y[h.type]
    }
  }

  // ---------------------------------------------------------------------------
  // 4. Qualified / caveat cases (fail either public-getter or `x: Z` requirement)
  // ---------------------------------------------------------------------------

  /*
    Object-private constructor parameters, trait parameters, and `private val` members:
    1. Exempt from variance checking (`+Z` also compiles).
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

    val covariantCtorAccepted: true = typeChecks("""
      import Example.__ContravariantDepBinders.HasA
      class CtorCo[+Z <: HasA](x: Z) { private val y: x.A = ??? }
    """)

    val publicGetterRejected: false = typeChecks("""
      import Example.__ContravariantDepBinders.HasA
      class CtorBad[-Z <: HasA](x: Z) { val y: x.A = ??? }
    """)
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

    def sub = checkContra[Lower]
    def subGadt = checkContra[ContravariantGadt]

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

    val covariantLowerRejected: false = typeChecks("""
      import Example.__ContravariantDepBinders.HasA
      trait Lower[+Z <: HasA] { type In >: Z <: HasA; val x: In; val y: x.A }
    """)

    val gadtSubtypeRejected: false = typeChecks("""
      import Example.__ContravariantDepBinders.{HasInt, LowerBoundedSupertype}
      def bad(e: LowerBoundedSupertype.ContravariantGadt[HasInt]): Unit = e match {
        case _: LowerBoundedSupertype.ContravariantGadt.Box[t] =>
          summon[t <:< HasInt]
      }
    """)
  }
}
