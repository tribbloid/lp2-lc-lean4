package Example.__TEMP

/**
  * Scala 3.10.1 compiler experiments probing subtyping, type inference, and avoidance behavior for
  * System D_<> (single unnamed type member + bounded intersection/union lattice + dependent functions).
  *
  * Every `summon` and singleton-typed `typeChecks` assertion (`true` / `false`) is verified directly
  * by `sbt compile` under Scala 3.10.1.
  */
object SysDDiamondExperiment {

  import Example.Preamble.*
  import scala.compiletime.testing.typeChecks

  trait A1
  trait A2
  trait B1
  trait B2
  trait C
  trait L1
  trait L2
  trait U1
  trait U2

  // Shared nominal carrier for the single `Type` member, used to separate DOT's universal type member
  // from Scala 3's restriction against selecting members on unions of unrelated structural refinements.
  trait HasType {
    type Type
  }

  // ---------------------------------------------------------------------------
  // 1. Bounded distributive lattice laws
  // ---------------------------------------------------------------------------
  object Lattice {
    summon[(A1 & A1) =:= A1]
    summon[(A1 | A1) =:= A1]
    summon[(A1 & Any) =:= A1]
    summon[(A1 | Nothing) =:= A1]
    summon[(A1 & Nothing) =:= Nothing]
    summon[(A1 | Any) =:= Any]
    summon[(A1 & A2) =:= (A2 & A1)]
    summon[(A1 | A2) =:= (A2 | A1)]

    summon[((A1 | A2) & C) <:< ((A1 & C) | (A2 & C))]
    summon[((A1 & C) | (A2 & C)) <:< ((A1 | A2) & C)]
    summon[((A1 & A2) | C) <:< ((A1 | C) & (A2 | C))]
    summon[((A1 | C) & (A2 | C)) <:< ((A1 & A2) | C)]
  }

  // ---------------------------------------------------------------------------
  // 2. Single type-member lattice subtyping and selection
  // ---------------------------------------------------------------------------
  object TypeMemberLattice {
    type M1 = HasType { type Type >: L1 <: U1 }
    type M2 = HasType { type Type >: L2 <: U2 }
    type MMergedAnd = HasType { type Type >: (L1 | L2) <: (U1 & U2) }
    type MMergedOr = HasType { type Type >: (L1 & L2) <: (U1 | U2) }

    type SM1 = { type Type >: L1 <: U1 }
    type SM2 = { type Type >: L2 <: U2 }
    type SMMergedAnd = { type Type >: (L1 | L2) <: (U1 & U2) }
    type SMMergedOr = { type Type >: (L1 & L2) <: (U1 | U2) }

    // Intersection of members is equivalent to the tightened interval member.
    summon[(M1 & M2) <:< MMergedAnd]
    summon[MMergedAnd <:< (M1 & M2)]
    summon[(SM1 & SM2) <:< SMMergedAnd]
    summon[SMMergedAnd <:< (SM1 & SM2)]

    // Union of members widens to the relaxed interval member, but NOT vice versa.
    summon[(M1 | M2) <:< MMergedOr]
    summon[(SM1 | SM2) <:< SMMergedOr]
    val unionMemberReverse: false = typeChecks("""
      import Example.__TEMP.SysDDiamondExperiment.TypeMemberLattice.*
      summon[MMergedOr <:< (M1 | M2)]
    """)

    // Selection on an intersected path immediately combines both branches' bounds.
    def selectAnd(x: M1 & M2)(l: L1 | L2): U1 & U2 = {
      val v: x.Type = l
      v
    }

    // On a union path `M1 | M2`, Scala 3.10.1 drops refinements during direct `x.Type` lookup,
    // even though `(M1 | M2) <:< MMergedOr` holds and upcasting to `MMergedOr` succeeds.
    val selectUnionDirect: false = typeChecks("""
      import Example.__TEMP.SysDDiamondExperiment.*
      import TypeMemberLattice.*
      def f(x: M1 | M2)(l: L1 & L2): U1 | U2 = { val v: x.Type = l; v }
    """)

    val selectStructuralOrDirect: false = typeChecks("""
      import Example.__TEMP.SysDDiamondExperiment.*
      import TypeMemberLattice.*
      def f(x: SM1 | SM2)(l: L1 & L2): U1 | U2 = { val v: x.Type = l; v }
    """)

    def selectOrViaJoin(x: M1 | M2)(l: L1 & L2): U1 | U2 = {
      val joined: MMergedOr = x
      val v: joined.Type = l
      v
    }

    // Nested selections through intersected members.
    type Outer1 = HasType { type Type <: HasType { type Type <: A1 } }
    type Outer2 = HasType { type Type <: HasType { type Type <: A2 } }
    def selectNestedAnd(x: Outer1 & Outer2)(y: x.Type)(v: y.Type): A1 & A2 = v
  }

  // ---------------------------------------------------------------------------
  // 3. Function intersections & unions (structural DepFn vs nominal Function1)
  // ---------------------------------------------------------------------------
  object FunctionLattice {
    type DF1 = DepFn[A1] { def apply(x: A1): B1 }
    type DF2 = DepFn[A2] { def apply(x: A2): B2 }
    type DF1Same = DepFn[A1] { def apply(x: A1): B2 }

    // Nominal Function1[-T, +R] collapses `(A1 => B1) & (A2 => B2)` to `(A1 | A2) => (B1 & B2)`
    // through generic class-parameter GLB, and therefore also accepts `a: A1 | A2` at call sites.
    summon[((A1 => B1) & (A2 => B2)) <:< ((A1 | A2) => (B1 & B2))]
    def fn1AppAndLeft(f: (A1 => B1) & (A2 => B2), a: A1): B1 = f(a)
    def fn1AppAndRight(f: (A1 => B1) & (A2 => B2), a: A2): B2 = f(a)
    def fn1AppAndBoth(f: (A1 => B1) & (A2 => B2), a: A1 & A2): B1 & B2 = f(a)
    def fn1AppAndUnionArg(f: (A1 => B1) & (A2 => B2), a: A1 | A2): B1 | B2 = f(a)
    def fn1AppOrBoth(f: (A1 => B1) | (A2 => B2), a: A1 & A2): B1 | B2 = f(a)
    val fn1AppOrOneOnly: false = typeChecks("""
      import Example.__TEMP.SysDDiamondExperiment.*
      def f(fn: (A1 => B1) | (A2 => B2), a: A1): B1 | B2 = fn(a)
    """)

    // Structural DepFn does NOT collapse `(DF1 & DF2)` to `A1 | A2 => B1 & B2` or `A1 | A2 => B1 | B2`:
    val depFnNoBcdToOrAnd: false = typeChecks("""
      import Example.__TEMP.SysDDiamondExperiment.*
      import FunctionLattice.*
      summon[(DF1 & DF2) <:< (Example.Preamble.DepFn[A1 | A2] { def apply(x: A1 | A2): B1 & B2 })]
    """)

    val depFnNoBcdToOrOr: false = typeChecks("""
      import Example.__TEMP.SysDDiamondExperiment.*
      import FunctionLattice.*
      summon[(DF1 & DF2) <:< (Example.Preamble.DepFn[A1 | A2] { def apply(x: A1 | A2): B1 | B2 })]
    """)

    // Same-domain intersection and union-of-functions subtyping DO hold for DepFn:
    val depFnSameDomainAnd: true = typeChecks("""
      import Example.__TEMP.SysDDiamondExperiment.*
      import FunctionLattice.*
      summon[(DF1 & DF1Same) <:< (Example.Preamble.DepFn[A1] { def apply(x: A1): B1 & B2 })]
    """)

    val depFnOrToAndOr: true = typeChecks("""
      import Example.__TEMP.SysDDiamondExperiment.*
      import FunctionLattice.*
      summon[(DF1 | DF2) <:< (Example.Preamble.DepFn[A1 & A2] { def apply(x: A1 & A2): B1 | B2 })]
    """)

    // Different-domain DepFn intersection creates distinct overloaded `apply` members alongside
    // `DepFn.apply(x: A1 | A2): Any`, so Scala's overload resolution does not merge `(DF1 & DF2)(a)`.
    val depFnAndToAndAnd: false = typeChecks("""
      import Example.__TEMP.SysDDiamondExperiment.*
      import FunctionLattice.*
      summon[(DF1 & DF2) <:< (Example.Preamble.DepFn[A1 & A2] { def apply(x: A1 & A2): B1 & B2 })]
    """)

    val depFnAppAndLeftResolvedToAny: false = typeChecks("""
      import Example.__TEMP.SysDDiamondExperiment.*
      import FunctionLattice.*
      def f(fn: DF1 & DF2, a: A1): B1 = fn(a)
    """)

    val depFnAppAndBothOverloadAmbiguous: false = typeChecks("""
      import Example.__TEMP.SysDDiamondExperiment.*
      import FunctionLattice.*
      def f(fn: DF1 & DF2, a: A1 & A2): B1 & B2 = fn(a)
    """)

    val depFnAppOrDirectDropsRefinement: false = typeChecks("""
      import Example.__TEMP.SysDDiamondExperiment.*
      import FunctionLattice.*
      def f(fn: DF1 | DF2, a: A1 & A2): B1 | B2 = fn(a)
    """)

    // Native Scala 3 dependent function types `(x: M) => ...` desugar to `Function1` refinements;
    // when intersected with a plain `Function1` (`NDF2`), the refinement `apply(x: M1): x.Type`
    // takes precedence in both orders (`NDF1 & NDF2` and `NDF2 & NDF1`), rejecting `a: M2`:
    type NDF1 = (x: TypeMemberLattice.M1) => x.Type
    type NDF2 = (x: TypeMemberLattice.M2) => B2
    val ndfAppAndLeft: true = typeChecks("""
      import Example.__TEMP.SysDDiamondExperiment.*
      import TypeMemberLattice.*
      import FunctionLattice.*
      def f(fn: NDF1 & NDF2)(a: M1): a.Type = fn(a)
    """)
    val ndfAppAndLeftFlipped: true = typeChecks("""
      import Example.__TEMP.SysDDiamondExperiment.*
      import TypeMemberLattice.*
      import FunctionLattice.*
      def f(fn: NDF2 & NDF1)(a: M1): a.Type = fn(a)
    """)
    val ndfAppAndRight: false = typeChecks("""
      import Example.__TEMP.SysDDiamondExperiment.*
      import TypeMemberLattice.*
      import FunctionLattice.*
      def f(fn: NDF1 & NDF2)(a: M2): B2 = fn(a)
    """)
    val ndfAppAndRightFlipped: false = typeChecks("""
      import Example.__TEMP.SysDDiamondExperiment.*
      import TypeMemberLattice.*
      import FunctionLattice.*
      def f(fn: NDF2 & NDF1)(a: M2): B2 = fn(a)
    """)
    val ndfAppAndBoth: false = typeChecks("""
      import Example.__TEMP.SysDDiamondExperiment.*
      import TypeMemberLattice.*
      import FunctionLattice.*
      def f(fn: NDF1 & NDF2)(a: M1 & M2): a.Type & B2 = fn(a)
    """)
    val ndfAppOrBoth: false = typeChecks("""
      import Example.__TEMP.SysDDiamondExperiment.*
      import TypeMemberLattice.*
      import FunctionLattice.*
      def f(fn: NDF1 | NDF2)(a: M1 & M2): a.Type | B2 = fn(a)
    """)
  }

  // ---------------------------------------------------------------------------
  // 4. Cross-branch bad bounds & uninhabited intersections
  // ---------------------------------------------------------------------------
  object BadBoundsAndUninhabited {
    // Scala 3.10.1 allows writing bad bounds in uncallable parameter annotations (and even exploiting
    // them inside the dead body), while rejecting any construction or call attempting to inhabit them.
    val paramCrossBranchBadBounds: true = typeChecks("""
      val f: ({ type Type = Int } & { type Type = String }) => Any = x => x
    """)

    val bodyExploitsBadBounds: true = typeChecks("""
      val f: ({ type Type = Int } & { type Type = String }) => Int = x => ("hi": x.Type)
    """)

    val paramDirectBadBounds: true = typeChecks("""
      val f: ({ type Type >: Any <: Nothing }) => Any = x => x
    """)

    val callBadBoundsRejected: false = typeChecks("""
      val f: ({ type Type = Int } & { type Type = String }) => Any = x => x
      val r = f(new { type Type = Int })
    """)

    val constructDirectBadBoundsRejected: false = typeChecks("""
      val v: { type Type >: Any <: Nothing } = new { type Type = Int }
    """)

    // Disjoint head intersections are NOT reduced to `Nothing` by Scala 3.10.1 subtyping.
    val intAndFnIsNothing: false = typeChecks("""
      summon[(Int & (Any => Any)) <:< Nothing]
    """)

    val intAndMemberIsNothing: false = typeChecks("""
      summon[(Int & { type Type = Int }) <:< Nothing]
    """)

    val fnAndMemberIsNothing: false = typeChecks("""
      summon[((Any => Any) & { type Type = Int }) <:< Nothing]
    """)
  }

  // ---------------------------------------------------------------------------
  // 5. Dependent-application avoidance on impure arguments & bottom behavior
  // ---------------------------------------------------------------------------
  object ImpureAvoidance {
    def mkBounded[L, U >: L](): HasType { type Type >: L <: U } = ???
    def mkExactAnd(): (HasType { type Type >: Int <: Any }) & (HasType { type Type >: Nothing <: Int }) = ???
    def mkUnionExact(): (HasType { type Type = Int }) | (HasType { type Type = String }) = ???
    def mkUnionBounded(): (HasType { type Type >: A1 <: B1 }) | (HasType { type Type >: A2 <: B2 }) = ???
    def mkBot(): Nothing = ???

    def depCov(x: HasType { type Type >: Nothing <: Int }): x.Type = ???
    def depContra(x: HasType { type Type >: Int <: Any }): x.Type => Boolean = ???
    def depInv(x: HasType { type Type >: Nothing <: Int }): HasType { type Type = x.Type } = ???
    def depContraInv(x: HasType { type Type >: Nothing <: Int }): (HasType { type Type = x.Type }) => Boolean = ???
    def depSelf(x: HasType): x.Type => x.Type = ???
    def depAndOut(x: HasType { type Type >: Nothing <: Int }): x.Type & Boolean = ???
    def depOrOut(x: HasType { type Type >: Nothing <: Int }): x.Type | Boolean = ???
    def depContraAnd(x: HasType { type Type >: Int <: Any }): (x.Type & Boolean) => Boolean = ???
    def depContraOr(x: HasType { type Type >: Int <: Any }): (x.Type | Boolean) => Boolean = ???

    // Covariant, contravariant, invariant, and lattice avoidance all succeed unannotated:
    val rCov = depCov(mkBounded[Nothing, Int]())
    summon[rCov.type <:< Int]

    val rContra = depContra(mkBounded[Int, Any]())
    summon[rContra.type <:< (Int => Boolean)]

    val rInv = depInv(mkBounded[Nothing, Int]())
    summon[rInv.type <:< (HasType { type Type >: Nothing <: Int })]

    val rAndOut = depAndOut(mkBounded[Nothing, Int]())
    summon[rAndOut.type <:< (Int & Boolean)]

    val rOrOut = depOrOut(mkBounded[Nothing, Int]())
    summon[rOrOut.type <:< (Int | Boolean)]

    val rContraAnd = depContraAnd(mkBounded[Int, Any]())
    summon[rContraAnd.type <:< ((Int & Boolean) => Boolean)]

    val rContraOr = depContraOr(mkBounded[Int, Any]())
    summon[rContraOr.type <:< ((Int | Boolean) => Boolean)]

    // Contravariant-invariant member: checking against `Nothing => Boolean` succeeds, whereas
    // unannotated inference fails in Scala 3.10.1 because it does not collapse the inverted member.
    val rContraInvChecked: Nothing => Boolean = depContraInv(mkBounded[Nothing, Int]())
    val rContraInvUnannotated: false = typeChecks("""
      import Example.__TEMP.SysDDiamondExperiment.ImpureAvoidance.*
      val r = depContraInv(mkBounded[Nothing, Int]())
    """)

    // Correlated `x.Type => x.Type`:
    // - Bounded member widens to `L => U` (`Int => Any`).
    // - Intersected bounds `{ Type >: Int <: Any } & { Type >: Nothing <: Int }` tighten to `Int => Int`.
    val rSelfBounded = depSelf(mkBounded[Int, Any]())
    summon[rSelfBounded.type <:< (Int => Any)]

    val rSelfExactAnd = depSelf(mkExactAnd())
    summon[rSelfExactAnd.type <:< (Int => Int)]

    // On a union argument `mkUnionExact()` / `mkUnionBounded()`, Scala 3.10.1's AvoidMap fails to
    // reduce `(M1 | M2)#Type` unless upcast to the joined member type first:
    val rSelfUnionExact = depSelf(mkUnionExact())
    val rSelfUnionExactMerged: false = typeChecks("""
      import Example.__TEMP.SysDDiamondExperiment.ImpureAvoidance.*
      summon[rSelfUnionExact.type <:< ((Int & String) => (Int | String))]
    """)
    val rSelfUnionExactTight: false = typeChecks("""
      import Example.__TEMP.SysDDiamondExperiment.ImpureAvoidance.*
      summon[rSelfUnionExact.type <:< ((Int => Int) | (String => String))]
    """)

    val rSelfUnionViaJoin = depSelf(mkUnionBounded(): HasType { type Type >: (A1 & A2) <: (B1 | B2) })
    summon[rSelfUnionViaJoin.type <:< ((A1 & A2) => (B1 | B2))]

    // Bottom argument & bottom callee in Scala 3.10.1:
    // - `idBool(mkBot())` infers `Boolean`, NOT `Nothing`.
    // - `depCov(mkBot())` fails both unannotated and checked against `Int`/`Nothing` because
    //   Scala's `Nothing` has no `Type` member for `?1.Type`.
    // - `(x: Nothing) => x(x)` fails because `Nothing` is not directly callable in Scala.
    def idBool(x: Boolean): Boolean = x
    val rBotOnBool = idBool(mkBot())
    summon[rBotOnBool.type <:< Boolean]
    val rBotOnBoolIsNothing: false = typeChecks("""
      import Example.__TEMP.SysDDiamondExperiment.ImpureAvoidance.*
      summon[rBotOnBool.type <:< Nothing]
    """)

    val rBotOnDepCovAsInt: false = typeChecks("""
      import Example.__TEMP.SysDDiamondExperiment.ImpureAvoidance.*
      val r: Int = depCov(mkBot())
    """)
    val rBotOnDepCovAsNothing: false = typeChecks("""
      import Example.__TEMP.SysDDiamondExperiment.ImpureAvoidance.*
      val r: Nothing = depCov(mkBot())
    """)
    val callNothingDirectly: false = typeChecks("""
      val f = (x: Nothing) => x(x)
    """)
  }
}
