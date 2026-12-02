package Example

object __GhelliPierceSimplified {

  import Preamble.*

  object Basic {

    type Negate1[-T] = AnyRef {
      type In >: T
      type Apply[+X <: In] <: X
    }

    type Negate2[-T] = AnyRef {
      type In >: T
      type Apply[Y <: In] <: Negate1[Y]
    }

    // Textbook Ghelli-Pierce bound `θ = ∀(X <: Top). ¬(∀(Y <: X). ¬Y)`.
    type ExpandingBound = AnyRef {
      type In >: Any
      type Apply[X] <: Negate1[Negate2[X]]
    }
  }
  object Elaborated {
    import Basic.*

    {
      case class Step[T0 <: ExpandingBound]() {
        // [1] T0 <:< Negate2[T0]
        summon[T0 <:< ExpandingBound] // [2]
        // [3] ExpandingBound <:< Negate2[T0]

        val lhs: ExpandingBound = ???
        val rhs: Negate2[T0] = ???

        // compare x.In bound
        summon[lhs.In >:> Any] // [4]
        summon[rhs.In >:> T0] // [5]
        summon[Any >:> T0] // [6]
        // successful, now ∀ T1, compare x.Apply[T1]
        type T1 <: T0
        summon[T1 <:< T0] // [7]

        type NLhs = lhs.Apply[T1]
        type NRhs = rhs.Apply[T1]
        summon[NLhs <:< Negate1[Negate2[T1]]] // [8]
        summon[NRhs <:< Negate1[T1]] // [9]
        // [10] Negate1[Negate2[T1]] <:< Negate1[T1]

        val nLhs: Negate1[Negate2[T1]] = (??? : NLhs)
        val nRhs: Negate1[T1] = (??? : NRhs)

        summon[nLhs.In >:> Negate2[T1]] // [11]
        summon[nRhs.In >:> T1] // [12]

        // [13] T1 <:< Negate2[T1]
        // Comparing the `Apply` upper bounds at a fresh `Z <: T1` gives the reflexive `Z <:< Z`.
      }

      // summon[ExpandingBound <:< Negate2[ExpandingBound]] // <- proving target

      // recursion 1: `ExpandingBound <:< Negate2[ExpandingBound]` -> `x0.T1 <:< Negate2[x0.T1]`
      object x0 extends Step[ExpandingBound]()

      // recursion 2: `x0.T1 <:< Negate2[x0.T1]` -> `x1.T1 <:< Negate2[x1.T1]`
      object x1 extends Step[x0.T1]()

      // recursion 3: `x1.T1 <:< Negate2[x1.T1]` -> `x2.T1 <:< Negate2[x2.T1]`
      object x2 extends Step[x1.T1]()

      // recursion 4: `x2.T1 <:< Negate2[x2.T1]` -> `x3.T1 <:< Negate2[x3.T1]`
      object x3 extends Step[x2.T1]()

      // The chain `x3.T1 <: x2.T1 <: x1.T1 <: x0.T1 <: ExpandingBound` expands indefinitely.
      summon[x3.T1 <:< ExpandingBound]
    }
  }
}
