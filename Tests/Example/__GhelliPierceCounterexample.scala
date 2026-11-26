package Example

object __GhelliPierceCounterexample {

  import Preamble.*

  type TypeSub[+T] = { type Only <: T }

  object Basic {

    // Structural encoding of F<: negation `∀(X <: T). X`.
    type Negate[-T] = { def apply(x: TypeSub[T]): x.Only }

    // // Unlike `(x: { type Type <: T }) => x.Type`, the structural encoding is contravariant in `T` directly.
    summon[Negate[Any] <:< Negate[Boolean]]
    def narrow(value: Negate[Any]): Negate[Boolean] = value

    // // Textbook Ghelli-Pierce bound `θ = ∀(X <: Top). ¬(∀(Y <: X). ¬Y)`.
    // type ExpandingBound = {
    //   def apply(x: TypeSub[Any]): Negate[{ def apply(y: TypeSub[x.Only]): Negate[y.Only] }]
    // }

    type Negate2[-T] = { def apply(y: TypeSub[T]): Negate[y.Only] }

    // Textbook Ghelli-Pierce bound `θ = ∀(X <: Top). ¬(∀(Y <: X). ¬Y)`.
    type ExpandingBound = {
      def apply(x: TypeSub[Any]): Negate[Negate2[x.Only]]
    }

    // In full F<: / DSub, checking `x0.Only <: ∀(X1 <: x0.Only). ¬X1` under `x0.Only <: ExpandingBound`
    // introduces `x1.Only <: x0.Only` and reduces to `x1.Only <: ∀(X2 <: x1.Only). ¬X2`, diverging.
    // Scala 3 instead retains the wider LHS parameter `x: TypeSub[Any]` when comparing dependent `apply` methods.

    // // Uncommenting the definition below triggers "Type mismatch" in Scala 3.10.0:
    // {
    //   def expandingSubtyping(x0: TypeSub[ExpandingBound])(value: x0.Only): {
    //     def apply(x1: TypeSub[x0.Only]): Negate[x1.Only]
    //   } = value

    //   { // Alternatively
    //     val x0: TypeSub[ExpandingBound] = ???

    //     // Ditto
    //     summon[x0.Only <:< Negate2[x0.Only]]
    //   }
    // }: @scala.annotation.nowarn("id=E129")
  }

  object Elaborated {

    type Negate[-T] = {

      type In >: TypeSub[T] // This should be Max[TypeSub[?]], but Scala doesn't have it.
      def apply(x: TypeSub[T]): x.Only
    }

    type Negate2[-T] = {

      type In >: TypeSub[T]
      def apply(y: TypeSub[T]): Negate[y.Only]
    }

    // Textbook Ghelli-Pierce bound `θ = ∀(X <: Top). ¬(∀(Y <: X). ¬Y)`.
    type ExpandingBound = {

      type In >: TypeSub[Any]
      def apply(x: TypeSub[Any]): Negate[Negate2[x.Only]]
    }

    {
      def step(x: TypeSub[ExpandingBound]): TypeSub[x.Only] = {

        // Left side:
        summon[x.Only <:< ExpandingBound]

        val lhs: ExpandingBound = ???
        summon[lhs.In >:> TypeSub[Any]]

        // Right side:
        val rhs: Negate2[x.Only] = ???
        summon[rhs.In >:> TypeSub[x.Only]]
        summon[TypeSub[x.Only] <:< TypeSub[Any]]

        // Covariant `apply` result at `xNext: TypeSub[x.Only]` reduces to
        // `Negate[Negate2[xNext.Only]] <:< Negate[xNext.Only]`:
        val xNext: TypeSub[x.Only] = ???
        val nLhs: Negate[Negate2[xNext.Only]] = ???
        val nRhs: Negate[xNext.Only] = ???
        summon[nLhs.In >:> TypeSub[Negate2[xNext.Only]]]
        summon[nRhs.In >:> TypeSub[xNext.Only]]

        // Contravariant `In` check reduces to `xNext.Only <:< Negate2[xNext.Only]`
        // (while `apply` at `z: TypeSub[xNext.Only]` is reflexive: `z.Only <:< z.Only`).
        val z: TypeSub[xNext.Only] = ???
        summon[z.Only <:< z.Only]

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
}
