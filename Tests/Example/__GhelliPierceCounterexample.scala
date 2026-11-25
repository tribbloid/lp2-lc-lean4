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
    //   def apply(x: TypeSub[Any]): Negate[{ def apply(y: TypeSub[x.Type]): Negate[y.Type] }]
    // }

    type Negate2[-T] = { def apply(y: TypeSub[T]): Negate[y.Only] }

    // Textbook Ghelli-Pierce bound `θ = ∀(X <: Top). ¬(∀(Y <: X). ¬Y)`.
    type ExpandingBound = {
      def apply(x: TypeSub[Any]): Negate[Negate2[x.Only]]
    }

    // In full F<: / DSub, checking `x0.Type <: ∀(X1 <: x0.Type). ¬X1` under `x0.Type <: ExpandingBound`
    // introduces `x1.Type <: x0.Type` and reduces to `x1.Type <: ∀(X2 <: x1.Type). ¬X2`, diverging.
    // Scala 3 instead retains the wider LHS parameter `x: TypeSub[Any]` when comparing dependent `apply` methods.

    // Uncommenting the definition below triggers "Type mismatch" in Scala 3.10.0:
    // {
    //   def expandingSubtyping(x0: TypeSub[ExpandingBound])(value: x0.Type): {
    //     def apply(x1: TypeSub[x0.Type]): Negate[x1.Type]
    //   } = value

    //   { // Alternatively
    //     val x0: TypeSub[ExpandingBound] = ???
    //     val x1: TypeSub[x0.Type] = ???

    //     // Ditto
    //     summon[x0.Type <:< Negate[x1.Type]]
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
      val a: TypeSub[ExpandingBound] = ???
      val x1: TypeSub[a.Only] = ???

      // summon[a.Type <:< Negate[x1.Type]] // <- proving target

      // recursion 1
      // Left side:
      summon[a.Only <:< ExpandingBound]

      // Right side:
      val y0: Negate[x1.Only] = ???
      summon[y0.In >:> TypeSub[x1.Only]]

      // recursion 2 .. TODO: insert more recursion here
    }

  }
}
