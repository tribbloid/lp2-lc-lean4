package Example

object __GhelliPierceSimplified {

  import Preamble.*

  trait T0

  object Basic {

    // Encoding of F<: negation `∀(X <: T). X` via `DepFn`.
    // `In` should be `Max[Sub[?]]`, but Scala doesn't have it.
    type Negate1[-T] = PolyFn[T] {
      def apply[I <: T](x: I): I
    }

    type Negate2[-T] = PolyFn[T] {
      def apply[I <: T](y: I): Negate1[I]
    }

    // Textbook Ghelli-Pierce bound `θ = ∀(X <: Top). ¬(∀(Y <: X). ¬Y)`.
    type ExpandingBound = PolyFn[Any] {
      def apply[I <: Any](x: I): Negate1[Negate2[I]]
    }
  }
  object Elaborated {
    import Basic.*

    case class Goal[L, R](
        sub: L, // left side
        sup: R // right side
    )

    {
      class Step[T0 <: ExpandingBound](val x0: T0) {

        type T1 <: T0

        summon[x0.type <:< T0] // [2]

        val lhs: T0 = ???
        summon[lhs.In >:> Any] // [4]

        val rhs: Negate2[x0.type] = ??? // [5]
        summon[x0.type <:< Any] // [6]

        // Compare the covariant `apply` results at the common argument x1.
        val x1: x0.type = ???
        val nLhs: Negate1[Negate2[x1.type]] = lhs.apply[x1.type](x1) // [7]
        val nRhs: Negate1[x1.type] = rhs.apply[x1.type](x1) // [8]
      }

      // def step[T0 <: ExpandingBound](x0: T0): Sub[x0.type] = {

      //   // [9] Negate1[Negate2[x1.type]] <:< Negate1[x1.type]
      //   // [10] x1.type <:< Negate2[x1.type]
      //   summon[nLhs.In >:> Sub[Negate2[x1.type]]] // [11]
      //   summon[nRhs.In >:> Sub[x1.type]] // [12]

      //   // [13] Sub[x1.type] <:< Sub[Negate2[x1.type]]
      //   // Comparing the `apply` results at a shared argument z gives the reflexive `z.type <:< z.type`.

      //   x1
      // }

      val a: ExpandingBound = ???

      // summon[a.type <:< Negate2[a.type]] // <- proving target

      summon[a.type <:< ExpandingBound]

      // // recursion 1: `a.type <:< Negate2[a.type]` -> `x1.type <:< Negate2[x1.type]`
      // val x1: a.type = step(a)

      // // recursion 2: `x1.type <:< Negate2[x1.type]` -> `x2.type <:< Negate2[x2.type]`
      // val x2: x1.type = step(x1)

      // // recursion 3: `x2.type <:< Negate2[x2.type]` -> `x3.type <:< Negate2[x3.type]`
      // val x3: x2.type = step(x2)

      // // The chain `x3.type <: x2.type <: x1.type <: a.type <: ExpandingBound` expands indefinitely.
      // summon[x3.type <:< ExpandingBound]
    }
  }

  // In full F<: / DSub, checking `x0.type <: ∀(X1 <: x0.type). ¬X1` under `x0.type <: ExpandingBound`
  // introduces `x1.type <: x0.type` and reduces to `x1.type <: ∀(X2 <: x1.type). ¬X2`, diverging.
  // Scala 3 instead retains the wider LHS parameter `x: Sub[Any]` when comparing dependent `apply` methods.

  // // Uncommenting the definition below triggers "Type mismatch" in Scala 3.10.0:
  // {
  //   def expandingSubtyping(x0: Sub[ExpandingBound])(value: x0.type): DepFn[Sub[x0.type]] {
  //     def apply(x1: Sub[x0.type]): Negate1[x1.type]
  //   } = value

  //   { // Alternatively
  //     val x0: Sub[ExpandingBound] = ???

  //     // Ditto
  //     summon[x0.type <:< Negate2[x0.type]]
  //   }
  //   }
  // }: @scala.annotation.nowarn("id=E129")
}
