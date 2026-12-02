package Example

object __GhelliPierceSimplified2 {

  import Preamble.*

  object Basic {

    type Negate1[-T] = AnyRef {}

    type Negate2[-T] = AnyRef {
      type Apply[Y <: T] <: Negate1[Y]
    }

    // Textbook Ghelli-Pierce bound `θ = ∀(X <: Top). ¬(∀(Y <: X). ¬Y)`.
    type Negate3[-T] = AnyRef {
      type Apply[X <: T] <: Negate1[Negate2[X]]
    }
    type ExpandingBound = Negate3[Any]

  }
  object Elaborated {
    import Basic.*

    summon[
      ExpandingBound <:< Negate2[ExpandingBound]
    ] // <- proving target, this should fail TODO: why it succeed? Draw a new mermaid diagram at the end of eponymous md file to show implication solving process, in the same style

    //   {
    //     case class Step[T0 <: ExpandingBound]() {
    //       // [1] T0 <:< Negate2[T0]
    //       summon[T0 <:< ExpandingBound] // [2]
    //       // [3] ExpandingBound <:< Negate2[T0]

    //       val lhs: ExpandingBound = ???
    //       val rhs: Negate2[T0] = ???

    //       // compare x.In bound
    //       summon[Any >:> T0] // [6]
    //       // successful, now ∀ T1, compare x.Apply[T1]
    //       type T1 <: T0
    //       summon[T1 <:< T0] // [7]

    //       summon[lhs.Apply[T1] <:< Negate1[Negate2[T1]]] // [8]
    //       summon[rhs.Apply[T1] <:< Negate1[T1]] // [9]
    //       // [10] Negate1[Negate2[T1]] <:< Negate1[T1]

    //       // using contravariance of Negate1[-?]
    //       // [13] T1 <:< Negate2[T1]
    //       // `Negate1` (`∀(X <: T). Top`) has trivial `Top <: Top` body comparison.
    //     }

    //     // recursion 1: `ExpandingBound <:< Negate2[ExpandingBound]` -> `x0.T1 <:< Negate2[x0.T1]`
    //     object x0 extends Step[ExpandingBound]()

    //     // recursion 2: `x0.T1 <:< Negate2[x0.T1]` -> `x1.T1 <:< Negate2[x1.T1]`
    //     object x1 extends Step[x0.T1]()

    //     // recursion 3: `x1.T1 <:< Negate2[x1.T1]` -> `x2.T1 <:< Negate2[x2.T1]`
    //     object x2 extends Step[x1.T1]()

    //     // recursion 4: `x2.T1 <:< Negate2[x2.T1]` -> `x3.T1 <:< Negate2[x3.T1]`
    //     object x3 extends Step[x2.T1]()

    //     // The chain `x3.T1 <: x2.T1 <: x1.T1 <: x0.T1 <: ExpandingBound` expands indefinitely.
    //     summon[x3.T1 <:< ExpandingBound]
    //   }
  }
}
