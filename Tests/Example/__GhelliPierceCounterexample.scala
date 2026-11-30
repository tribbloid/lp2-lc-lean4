package Example

object __GhelliPierceCounterexample {

  import Preamble.*

  type TypeSub[+T] = { type Only <: T }

  object Basic {

    // Encoding of F<: negation `∀(X <: T). X` via `DepFn`.
    // `In` should be `Max[TypeSub[?]]`, but Scala doesn't have it.
    type Negate[-T] = DepFn[TypeSub[T]] { def apply(x: TypeSub[T]): x.Only }

    // // Unlike `(x: { type Type <: T }) => x.Type`, the structural encoding is contravariant in `T` directly.
    summon[Negate[Any] <:< Negate[Boolean]]
    def narrow(value: Negate[Any]): Negate[Boolean] = value

    // // Textbook Ghelli-Pierce bound `θ = ∀(X <: Top). ¬(∀(Y <: X). ¬Y)`.
    // type ExpandingBound = DepFn[TypeSub[Any]] {
    //   def apply(x: TypeSub[Any]): Negate[DepFn[TypeSub[x.Only]] { def apply(y: TypeSub[x.Only]): Negate[y.Only] }]
    // }

    type Negate2[-T] = DepFn[TypeSub[T]] { def apply(y: TypeSub[T]): Negate[y.Only] }

    // Textbook Ghelli-Pierce bound `θ = ∀(X <: Top). ¬(∀(Y <: X). ¬Y)`.
    type ExpandingBound = DepFn[TypeSub[Any]] {
      def apply(x: TypeSub[Any]): Negate[Negate2[x.Only]]
    }
  }
  object Elaborated {
    import Basic.*

    case class Goal[L, R](
        sub: L, // left side
        sup: R // right side
    )

    {
      def step(x: TypeSub[ExpandingBound]): TypeSub[x.Only] = {
        // [1] Check `x.Only <:< Negate2[x.Only]`.

        // Left side:
        summon[x.Only <:< ExpandingBound] // [2] Use the upper bound declared by x's type.
        // [3] Check `ExpandingBound <:< Negate2[x.Only]` using that upper bound.

        val lhs: ExpandingBound = ???
        summon[lhs.In >:> TypeSub[Any]] // [4] The inherited lower bound of lhs.In.

        // Right side:
        val rhs: Negate2[x.Only] = ??? // [5] Inherits `TypeSub[x.Only] <:< rhs.In`.
        summon[TypeSub[x.Only] <:< TypeSub[Any]] // [6] Widen the bound of Only for the common argument.

        { // terms/values in this block should be excluded by all plot
          val lhsMin = DepFn.MinOf(lhs)
          val rhsMin = DepFn.MinOf(rhs)

          summon[lhsMin.In >:> rhsMin.In]
        }

        // Compare the covariant `apply` results at the common argument xNext.
        val xNext: TypeSub[x.Only] = ???
        val nLhs: Negate[Negate2[xNext.Only]] = lhs.apply(xNext) // [7] Declared upper bound of lhs(xNext).type.
        // [8] The declared upper bound of rhs(xNext).type is `Negate[xNext.Only]`.
        // [9] Check `Negate[Negate2[xNext.Only]] <:< Negate[xNext.Only]`.
        summon[nLhs.In >:> TypeSub[Negate2[xNext.Only]]] // [10] The inherited lower bound of nLhs.In.

        val nRhs = rhs.apply(xNext)
        summon[nRhs.In >:> TypeSub[xNext.Only]]

        // [11] Check the contravariant input goal `TypeSub[xNext.Only] <:< nLhs.In`.
        // [12] Use the lower bound of nLhs.In and check `TypeSub[xNext.Only] <:< TypeSub[Negate2[xNext.Only]]`.
        // [13] Compare the upper bounds of Only by checking `xNext.Only <:< Negate2[xNext.Only]`.
        // Comparing the `apply` results at a shared argument z gives the reflexive `z.Only <:< z.Only`.

        // This witness illustrates the declared upper bound of Only.
        val w: TypeSub[xNext.Only] = ??? // TODO: what's the purpose of this in implication search? explain or delete it
        summon[w.Only <:< xNext.Only]

        xNext
      }

      val a: TypeSub[ExpandingBound] = ???

      // summon[a.Only <:< Negate2[a.Only]] // <- proving target

      summon[a.Only <:< ExpandingBound]

      // recursion 1: `a.Only <:< Negate2[a.Only]` -> `x1.Only <:< Negate2[x1.Only]`
      val x1: TypeSub[a.Only] = step(a)

      // recursion 2: `x1.Only <:< Negate2[x1.Only]` -> `x2.Only <:< Negate2[x2.Only]`
      val x2: TypeSub[x1.Only] = step(x1)

      // recursion 3: `x2.Only <:< Negate2[x2.Only]` -> `x3.Only <:< Negate2[x3.Only]`
      val x3: TypeSub[x2.Only] = step(x2)

      // The chain `x3.Only <: x2.Only <: x1.Only <: a.Only <: ExpandingBound` expands indefinitely.
      summon[x3.Only <:< ExpandingBound]
    }
  }

  // In full F<: / DSub, checking `x0.Only <: ∀(X1 <: x0.Only). ¬X1` under `x0.Only <: ExpandingBound`
  // introduces `x1.Only <: x0.Only` and reduces to `x1.Only <: ∀(X2 <: x1.Only). ¬X2`, diverging.
  // Scala 3 instead retains the wider LHS parameter `x: TypeSub[Any]` when comparing dependent `apply` methods.

  // // Uncommenting the definition below triggers "Type mismatch" in Scala 3.10.0:
  // {
  //   def expandingSubtyping(x0: TypeSub[ExpandingBound])(value: x0.Only): DepFn[TypeSub[x0.Only]] {
  //     def apply(x1: TypeSub[x0.Only]): Negate[x1.Only]
  //   } = value

  //   { // Alternatively
  //     val x0: TypeSub[ExpandingBound] = ???

  //     // Ditto
  //     summon[x0.Only <:< Negate2[x0.Only]]
  //   }
  // }: @scala.annotation.nowarn("id=E129")
}
