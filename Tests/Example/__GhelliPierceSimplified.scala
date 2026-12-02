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

    // // Encoding of F<: negation `∀(X <: T). X` via `DepFn`.
    // // `In` should be `Max[Sub[?]]`, but Scala doesn't have it.
    // type Negate1[-T] = DepFn[T] {
    //   def apply(x: T): x.type
    // }

    // type Negate2[-T] = DepFn[T] {
    //   def apply(y: T): Negate1[y.type]
    // }

    // // Textbook Ghelli-Pierce bound `θ = ∀(X <: Top). ¬(∀(Y <: X). ¬Y)`.
    // type ExpandingBound = DepFn[Any] {
    //   def apply(x: Any): Negate1[Negate2[x.type]]
    // }
  }
  object Elaborated {
    import Basic.*

    {
      case class Step[T0 <: ExpandingBound]() {
        // [1] Start with T0 <: Negate2[T0].
        // [2] Follow the upper bound T0 <: ExpandingBound.
        // [3] Compare ExpandingBound <: Negate2[T0].

        val lhs: T0 = ???
        val rhs: Negate2[T0] = ??? // [4] Look up the right-hand quantifier bound T0.
        // [5] Check T0 <: Any.

        type T1 <: T0 // [6] Introduce a fresh variable under the right-hand bound.

        type NLhs = lhs.Apply[T1]
        type NRhs = rhs.Apply[T1]
        // [7] Compare NLhs <: NRhs at the shared type argument T1.

        val nLhs: NLhs = ???
        val nRhs: NRhs = ???

        summon[nLhs.In >:> Negate2[T1]] // [8] Look up the left Negate1 bound Negate2[T1].
        summon[nRhs.In >:> T1] // [9] Look up the right Negate1 bound T1.

        // [10] T1 <: Negate2[T1] repeats the initial goal with T1.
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
