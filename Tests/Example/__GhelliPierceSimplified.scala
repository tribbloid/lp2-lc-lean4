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
        // val x0: T0 = ???
        // summon[x0.type <:< T0] // [2]

        val lhs: T0 = ???
        // summon[lhs.In >:> Any] // [4]

        val rhs: Negate2[T0] = ??? // [5]
        // summon[x0.type <:< Any] // [6]

        type T1 <: T0

        // Compare the covariant `apply` results at the common argument x1.
        // val x1: T1 = ???

        type NLhs = lhs.Apply[T1] // [7]

        type NRhs = rhs.Apply[T1] // [8]

        val nLhs: NLhs = ???
        val nRhs: NRhs = ???

        // val nLhs: Negate1[Negate2[x1.type]] = lhs.Apply[T1] // [7]
        // val nRhs = rhs.apply(x1) // [8]

        // [9] Negate1[Negate2[x1.type]] <:< Negate1[x1.type]
        // [10] x1.type <:< Negate2[x1.type]
        summon[nLhs.In >:> Negate2[T1]] // [11]
        summon[nRhs.In >:> T1] // [12]

        // [13] Sub[x1.type] <:< Sub[Negate2[x1.type]]
        // Comparing the `apply` results at a shared argument z gives the reflexive `z.type <:< z.type`.
      }

      summon[ExpandingBound <:< Negate2[ExpandingBound]] // <- proving target

      object x0 extends Step[ExpandingBound]()

      object x1 extends Step[x0.T1]()

      object x2 extends Step[x1.T1]()

      object x3 extends Step[x2.T1]()

      // The chain `x3.type <: x2.type <: x1.type <: a.type <: ExpandingBound` expands indefinitely.
      summon[x3.T1 <:< Negate2[ExpandingBound]]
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
