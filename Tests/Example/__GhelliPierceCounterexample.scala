package Example

object __GhelliPierceCounterexample {

  import Preamble.*

  type Sub[+T] = { type Peer <: T }

  object Basic {

    // Encoding of F<: negation `∀(X <: T). X` via `DepFn`.
    // `In` should be `Max[Sub[?]]`, but Scala doesn't have it.
    type Negate1[-T] = DepFn[Sub[T]] { def apply(x: Sub[T]): x.Peer }

    // // Unlike `(x: { type Type <: T }) => x.Type`, the structural encoding is contravariant in `T` directly.
    summon[Negate1[Any] <:< Negate1[Boolean]]
    def narrow(value: Negate1[Any]): Negate1[Boolean] = value

    // // Textbook Ghelli-Pierce bound `θ = ∀(X <: Top). ¬(∀(Y <: X). ¬Y)`.
    // type ExpandingBound = DepFn[Sub[Any]] {
    //   def apply(x: Sub[Any]): Negate1[DepFn[Sub[x.Peer]] { def apply(y: Sub[x.Peer]): Negate1[y.Peer] }]
    // }

    type Negate2[-T] = DepFn[Sub[T]] { def apply(y: Sub[T]): Negate1[y.Peer] }

    // Textbook Ghelli-Pierce bound `θ = ∀(X <: Top). ¬(∀(Y <: X). ¬Y)`.
    type ExpandingBound = DepFn[Sub[Any]] {
      def apply(x: Sub[Any]): Negate1[Negate2[x.Peer]]
    }
  }
  object Elaborated {
    import Basic.*

    case class Goal[L, R](
        sub: L, // left side
        sup: R // right side
    )

    {
      def step[T0 <: ExpandingBound](x0: Sub[T0]): Sub[x0.Peer] = {
        // [1] x0.Peer <:< Negate2[x0.Peer]

        // Left side:
        summon[x0.Peer <:< T0] // [2]
        // [3] T <:< Negate2[x0.Peer]

        val lhs: T0 = ???
        summon[lhs.In >:> Sub[Any]] // [4]

        // Right side:
        val rhs: Negate2[x0.Peer] = ??? // [5]
        summon[Sub[x0.Peer] <:< Sub[Any]] // [6]

        { // terms/values in this block should be excluded by all plot
          val lhsMin = DepFn.MinOf(lhs)
          val rhsMin = DepFn.MinOf(rhs)

          summon[lhsMin.In >:> rhsMin.In]
        }

        // Compare the covariant `apply` results at the common argument x1.
        val x1: Sub[x0.Peer] = ???
        val nLhs: Negate1[Negate2[x1.Peer]] = lhs.apply(x1) // [7]
        val nRhs: Negate1[x1.Peer] = rhs.apply(x1) // [8]
        // [9] Negate1[Negate2[x1.Peer]] <:< Negate1[x1.Peer]
        // [10] x1.Peer <:< Negate2[x1.Peer]
        summon[nLhs.In >:> Sub[Negate2[x1.Peer]]] // [11]
        summon[nRhs.In >:> Sub[x1.Peer]] // [12]

        // [13] Sub[x1.Peer] <:< Sub[Negate2[x1.Peer]]
        // Comparing the `apply` results at a shared argument z gives the reflexive `z.Peer <:< z.Peer`.

        x1
      }

      val a: Sub[ExpandingBound] = ???

      // summon[a.Peer <:< Negate2[a.Peer]] // <- proving target

      summon[a.Peer <:< ExpandingBound]

      // recursion 1: `a.Peer <:< Negate2[a.Peer]` -> `x1.Peer <:< Negate2[x1.Peer]`
      val x1: Sub[a.Peer] = step(a)

      // recursion 2: `x1.Peer <:< Negate2[x1.Peer]` -> `x2.Peer <:< Negate2[x2.Peer]`
      val x2: Sub[x1.Peer] = step(x1)

      // recursion 3: `x2.Peer <:< Negate2[x2.Peer]` -> `x3.Peer <:< Negate2[x3.Peer]`
      val x3: Sub[x2.Peer] = step(x2)

      // The chain `x3.Peer <: x2.Peer <: x1.Peer <: a.Peer <: ExpandingBound` expands indefinitely.
      summon[x3.Peer <:< ExpandingBound]
    }
  }

  // In full F<: / DSub, checking `x0.Peer <: ∀(X1 <: x0.Peer). ¬X1` under `x0.Peer <: ExpandingBound`
  // introduces `x1.Peer <: x0.Peer` and reduces to `x1.Peer <: ∀(X2 <: x1.Peer). ¬X2`, diverging.
  // Scala 3 instead retains the wider LHS parameter `x: Sub[Any]` when comparing dependent `apply` methods.

  // // Uncommenting the definition below triggers "Type mismatch" in Scala 3.10.0:
  // {
  //   def expandingSubtyping(x0: Sub[ExpandingBound])(value: x0.Peer): DepFn[Sub[x0.Peer]] {
  //     def apply(x1: Sub[x0.Peer]): Negate1[x1.Peer]
  //   } = value

  //   { // Alternatively
  //     val x0: Sub[ExpandingBound] = ???

  //     // Ditto
  //     summon[x0.Peer <:< Negate2[x0.Peer]]
  //   }
  // }: @scala.annotation.nowarn("id=E129")
}
