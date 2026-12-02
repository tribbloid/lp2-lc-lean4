package Example

object __GhelliPierceSimplified {

  import Preamble.*

  trait T0

  object Basic {

    type Negate1[-T] = AnyRef {
      type In >: T
      type Apply[+X <: In] = X
    }

    type Negate2[-T] = AnyRef {
      type In >: T
      type Apply[Y <: In] = Negate1[Y]
    }

    // Textbook Ghelli-Pierce bound `θ = ∀(X <: Top). ¬(∀(Y <: X). ¬Y)`.
    type ExpandingBound = AnyRef {
      type In >: Any
      type Apply[X] = Negate1[Negate2[X]]
    }
  }
  object Elaborated {
    import Basic.*

    {
      case class Step[T0 <: ExpandingBound]() {
        // [1] Start with T0 <: Negate2[T0].
        summon[T0 <:< ExpandingBound] // [2] Follow the upper bound T0 <: ExpandingBound.
        // [3] Compare ExpandingBound <: Negate2[T0].

        val lhs: T0 = ???
        val rhs: Negate2[T0] = ???
        summon[rhs.In >:> T0] // [4] Look up the right-hand quantifier bound T0.

        type T1 <: T0
        summon[T1 <:< T0] // [5] Introduce a fresh variable under the right-hand bound.

        type NLhs = lhs.Apply[T1]
        type NRhs = rhs.Apply[T1]
        // [6] Compare NLhs <: NRhs at the shared type argument T1.

        val nLhs: NLhs = ???
        val nRhs: NRhs = ???

        summon[nLhs.In >:> Negate2[T1]] // [7] Look up the left Negate1 bound Negate2[T1].
        summon[nRhs.In >:> T1] // [8] Look up the right Negate1 bound T1.

        // [9] T1 <: Negate2[T1] repeats the initial goal with T1.
        // The Negate1 bodies compare reflexively at a fresh Z <: T1.
      }

      // The seed is ExpandingBound <: Negate2[ExpandingBound].

      object x0 extends Step[ExpandingBound]()

      object x1 extends Step[x0.T1]()

      object x2 extends Step[x1.T1]()

      object x3 extends Step[x2.T1]()

      // The chain x3.T1 <: x2.T1 <: x1.T1 <: x0.T1 <: ExpandingBound extends indefinitely.
      // The next goal is x3.T1 <: Negate2[x3.T1].
    }
  }
}
