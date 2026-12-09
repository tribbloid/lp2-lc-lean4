package Example.__TEMP

/**
  * Scala 3.10.1 compiler experiments probing subtyping, type inference, and avoidance behavior for System D_<> (single
  * unnamed type member + bounded intersection/union lattice + dependent functions).
  *
  * Positive assertions are direct `summon` / typed `val` / `def` declarations (or `true`-typed `typeChecks(...)`
  * bindings where direct definitions hit a Scala 3.10.1 Erasure crash); negative assertions are `false`-typed
  * `typeChecks(...)` bindings, all verified directly by `sbt compile` under Scala 3.10.1.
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
    type MMergedAnd = HasType { type Type >: L1 | L2 <: U1 & U2 }
    type MMergedOr = HasType { type Type >: L1 & L2 <: U1 | U2 }

    type SM1 = { type Type >: L1 <: U1 }
    type SM2 = { type Type >: L2 <: U2 }
    type SMMergedAnd = { type Type >: L1 | L2 <: U1 & U2 }
    type SMMergedOr = { type Type >: L1 & L2 <: U1 | U2 }

    // Intersection of members is equivalent to the tightened interval member.
    summon[(M1 & M2) <:< MMergedAnd]
    summon[MMergedAnd <:< (M1 & M2)]
    summon[(SM1 & SM2) <:< SMMergedAnd]
    summon[SMMergedAnd <:< (SM1 & SM2)]

    // Union of members widens to the relaxed interval member, but NOT vice versa.
    summon[(M1 | M2) <:< MMergedOr]
    summon[(SM1 | SM2) <:< SMMergedOr]
    val unionMemberReverse: false = typeChecks("summon[MMergedOr <:< (M1 | M2)]")

    // Selection on an intersected path immediately combines both branches' bounds.
    def selectAnd(x: M1 & M2)(l: L1 | L2): U1 & U2 = {
      val v: x.Type = l
      v
    }

    // On a union path `M1 | M2` (or `SM1 | SM2`), Scala 3.10.1 drops refinements during direct
    // `x.Type` lookup, even though `(M1 | M2) <:< MMergedOr` holds and upcasting succeeds.
    val selectUnionDirect: false = typeChecks("def f(x: M1 | M2)(l: L1 & L2): U1 | U2 = { val v: x.Type = l; v }")
    val selectStructuralOrDirect: false = typeChecks(
      "def f(x: SM1 | SM2)(l: L1 & L2): U1 | U2 = { val v: x.Type = l; v }"
    )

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
    import TypeMemberLattice.*

    type Fn12 = (A1 => B1) & (A2 => B2)
    type Fn1Or2 = (A1 => B1) | (A2 => B2)

    type DF1 = DepFn[A1] { def apply(x: A1): B1 }
    type DF2 = DepFn[A2] { def apply(x: A2): B2 }
    type DF1Same = DepFn[A1] { def apply(x: A1): B2 }

    // Nominal Function1[-T, +R] collapses `(A1 => B1) & (A2 => B2)` to `(A1 | A2) => (B1 & B2)`
    // through generic class-parameter GLB, and therefore accepts `a: A1 | A2` with result `B1 & B2`.
    summon[Fn12 <:< (A1 | A2 => B1 & B2)]
    def fn1AppAndLeft(f: Fn12, a: A1): B1 = f(a)
    def fn1AppAndRight(f: Fn12, a: A2): B2 = f(a)
    def fn1AppAndBoth(f: Fn12, a: A1 & A2): B1 & B2 = f(a)
    def fn1AppAndUnionArg(f: Fn12, a: A1 | A2): B1 & B2 = f(a)
    def fn1AppOrBoth(f: Fn1Or2, a: A1 & A2): B1 | B2 = f(a)
    val fn1AppOrOneOnly: false = typeChecks("def f(fn: Fn1Or2, a: A1): B1 | B2 = fn(a)")

    // Structural DepFn does NOT collapse `DF1 & DF2` to `A1 | A2 => B1 & B2` or `A1 | A2 => B1 | B2`:
    val depFnNoBcdToOrAnd: false = typeChecks(
      "summon[(DF1 & DF2) <:< (DepFn[A1 | A2] { def apply(x: A1 | A2): B1 & B2 })]"
    )
    val depFnNoBcdToOrOr: false = typeChecks(
      "summon[(DF1 & DF2) <:< (DepFn[A1 | A2] { def apply(x: A1 | A2): B1 | B2 })]"
    )

    // Same-domain intersection and union-of-functions subtyping DO hold for DepFn:
    summon[(DF1 & DF1Same) <:< (DepFn[A1] { def apply(x: A1): B1 & B2 })]
    summon[(DF1 | DF2) <:< (DepFn[A1 & A2] { def apply(x: A1 & A2): B1 | B2 })]

    // Different-domain DepFn intersection creates distinct overloaded `apply` members alongside
    // `DepFn.apply(x: A1 | A2): Any`, so Scala's overload resolution does not merge `(DF1 & DF2)(a)`.
    val depFnAndToAndAnd: false = typeChecks(
      "summon[(DF1 & DF2) <:< (DepFn[A1 & A2] { def apply(x: A1 & A2): B1 & B2 })]"
    )
    val depFnAppAndLeftResolvedToAny: false = typeChecks("def f(fn: DF1 & DF2, a: A1): B1 = fn(a)")
    val depFnAppAndBothOverloadAmbiguous: false = typeChecks("def f(fn: DF1 & DF2, a: A1 & A2): B1 & B2 = fn(a)")

    // On a union `DF1 | DF2`, direct `fn(a)` drops the structural `apply` refinements to `DepFn`'s `Any`.
    val depFnAppOrDirectDropsRefinement: false = typeChecks("def f(fn: DF1 | DF2, a: A1 & A2): B1 | B2 = fn(a)")

    // Native Scala 3 dependent function types `(x: M) => ...` desugar to `Function1` refinements;
    // when intersected with a plain `Function1` (`NDF2`), typer lets the refinement `apply(x: M1): x.Type`
    // take precedence in both orders (rejecting `a: M2`), though direct definitions crash Scala 3.10.1's
    // Erasure phase (`no owner from <none>/<none> in fn.apply`), so the positive checks stay in `typeChecks`:
    type NDF1 = (x: M1) => x.Type
    type NDF2 = (x: M2) => B2
    val ndfAppAndLeft: true = typeChecks("def f(fn: NDF1 & NDF2)(a: M1): a.Type = fn(a)")
    val ndfAppAndLeftFlipped: true = typeChecks("def f(fn: NDF2 & NDF1)(a: M1): a.Type = fn(a)")
    val ndfAppAndRight: false = typeChecks("def f(fn: NDF1 & NDF2)(a: M2): B2 = fn(a)")
    val ndfAppAndRightFlipped: false = typeChecks("def f(fn: NDF2 & NDF1)(a: M2): B2 = fn(a)")
    val ndfAppAndBoth: false = typeChecks("def f(fn: NDF1 & NDF2)(a: M1 & M2): a.Type & B2 = fn(a)")
    val ndfAppOrBoth: false = typeChecks("def f(fn: NDF1 | NDF2)(a: M1 & M2): a.Type | B2 = fn(a)")
  }

  // ---------------------------------------------------------------------------
  // 4. Cross-branch bad bounds & uninhabited intersections
  // ---------------------------------------------------------------------------
  object BadBoundsAndUninhabited {
    // Scala 3.10.1 allows writing bad bounds in uncallable parameter annotations (and even exploiting
    // them inside the dead body), while rejecting any construction or call attempting to inhabit them.
    val paramCrossBranchBadBounds: ({ type Type = Int } & { type Type = String }) => Any = x => x
    val bodyExploitsBadBounds: ({ type Type = Int } & { type Type = String }) => Int = x => "hi": x.Type
    val paramDirectBadBounds: ({ type Type >: Any <: Nothing }) => Any = x => x

    val callBadBoundsRejected: false = typeChecks("paramCrossBranchBadBounds(new { type Type = Int })")
    val constructDirectBadBoundsRejected: false = typeChecks(
      "val v: { type Type >: Any <: Nothing } = new { type Type = Int }"
    )

    // Disjoint head intersections are NOT reduced to `Nothing` by Scala 3.10.1 subtyping.
    val intAndFnIsNothing: false = typeChecks("summon[(Int & (Any => Any)) <:< Nothing]")
    val intAndMemberIsNothing: false = typeChecks("summon[(Int & { type Type = Int }) <:< Nothing]")
    val fnAndMemberIsNothing: false = typeChecks("summon[((Any => Any) & { type Type = Int }) <:< Nothing]")
  }

  // ---------------------------------------------------------------------------
  // 5. Dependent-application avoidance on impure arguments & bottom behavior
  // ---------------------------------------------------------------------------
  object ImpureAvoidance {
    type MSubInt = HasType { type Type >: Nothing <: Int }
    type MSupInt = HasType { type Type >: Int <: Any }

    def mkBounded[L, U >: L](): HasType { type Type >: L <: U } = ???
    def mkExactAnd(): MSupInt & MSubInt = ???
    def mkUnionExact(): (HasType { type Type = Int }) | (HasType { type Type = String }) = ???
    def mkUnionBounded(): (HasType { type Type >: A1 <: B1 }) | (HasType { type Type >: A2 <: B2 }) = ???
    def mkBot(): Nothing = ???

    def depCov(x: MSubInt): x.Type = ???
    def depContra(x: MSupInt): x.Type => Boolean = ???
    def depInv(x: MSubInt): HasType { type Type = x.Type } = ???
    def depContraInv(x: MSubInt): (HasType { type Type = x.Type }) => Boolean = ???
    def depSelf(x: HasType): x.Type => x.Type = ???
    def depAndOut(x: MSubInt): x.Type & Boolean = ???
    def depOrOut(x: MSubInt): x.Type | Boolean = ???
    def depContraAnd(x: MSupInt): (x.Type & Boolean) => Boolean = ???
    def depContraOr(x: MSupInt): (x.Type | Boolean) => Boolean = ???

    // Covariant, contravariant, invariant, and lattice avoidance all succeed unannotated:
    val rCov = depCov(mkBounded[Nothing, Int]())
    summon[rCov.type <:< Int]

    val rContra = depContra(mkBounded[Int, Any]())
    summon[rContra.type <:< (Int => Boolean)]

    val rInv = depInv(mkBounded[Nothing, Int]())
    summon[rInv.type <:< MSubInt]

    val rAndOut = depAndOut(mkBounded[Nothing, Int]())
    summon[rAndOut.type <:< (Int & Boolean)]

    val rOrOut = depOrOut(mkBounded[Nothing, Int]())
    summon[rOrOut.type <:< (Int | Boolean)]

    val rContraAnd = depContraAnd(mkBounded[Int, Any]())
    summon[rContraAnd.type <:< (Int & Boolean => Boolean)]

    val rContraOr = depContraOr(mkBounded[Int, Any]())
    summon[rContraOr.type <:< (Int | Boolean => Boolean)]

    // Contravariant-invariant member: checking against `Nothing => Boolean` succeeds, whereas
    // unannotated inference fails in Scala 3.10.1 because it does not collapse the inverted member.
    val rContraInvChecked: Nothing => Boolean = depContraInv(mkBounded[Nothing, Int]())
    val rContraInvUnannotated: false = typeChecks("val r = depContraInv(mkBounded[Nothing, Int]())")

    // Correlated `x.Type => x.Type`:
    // - Bounded member widens to `L => U` (`Int => Any`).
    // - Intersected bounds `MSupInt & MSubInt` tighten to `Int => Int`.
    val rSelfBounded = depSelf(mkBounded[Int, Any]())
    summon[rSelfBounded.type <:< (Int => Any)]

    val rSelfExactAnd = depSelf(mkExactAnd())
    summon[rSelfExactAnd.type <:< (Int => Int)]

    // On a union argument `mkUnionExact()` / `mkUnionBounded()`, Scala 3.10.1's AvoidMap fails to
    // reduce `(M1 | M2)#Type` unless upcast to the joined member type first:
    val rSelfUnionExact = depSelf(mkUnionExact())
    val rSelfUnionExactMerged: false = typeChecks("summon[rSelfUnionExact.type <:< (Int & String => Int | String)]")
    val rSelfUnionExactTight: false = typeChecks("summon[rSelfUnionExact.type <:< ((Int => Int) | (String => String))]")

    val rSelfUnionViaJoin = depSelf(mkUnionBounded(): HasType { type Type >: A1 & A2 <: B1 | B2 })
    summon[rSelfUnionViaJoin.type <:< (A1 & A2 => B1 | B2)]

    // Bottom argument & bottom callee in Scala 3.10.1:
    // - `idBool(mkBot())` infers `Boolean`, NOT `Nothing`.
    // - `depCov(mkBot())` fails unannotated and checked against `Int` or `Nothing` because
    //   Scala's `Nothing` has no `Type` member for `?1.Type`.
    // - `(x: Nothing) => x(x)` fails because `Nothing` is not directly callable in Scala.
    def idBool(x: Boolean): Boolean = x
    val rBotOnBool = idBool(mkBot())
    summon[rBotOnBool.type <:< Boolean]
    val rBotOnBoolIsNothing: false = typeChecks("summon[rBotOnBool.type <:< Nothing]")

    val rBotOnDepCovUnannotated: false = typeChecks("val r = depCov(mkBot())")
    val rBotOnDepCovAsInt: false = typeChecks("val r: Int = depCov(mkBot())")
    val rBotOnDepCovAsNothing: false = typeChecks("val r: Nothing = depCov(mkBot())")
    val callNothingDirectly: false = typeChecks("val f = (x: Nothing) => x(x)")
  }
}
