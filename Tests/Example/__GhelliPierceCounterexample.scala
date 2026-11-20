package Example

object __GhelliPierceCounterexample {

  type TypeSub[+T] = { type Type <: T }

  object Primary {

    // Structural encoding of F<: negation `∀(X <: T). X`, following `__DepFnRemark`.
    type Negate[-T] = { def apply(x: TypeSub[T]): x.Type }

    // .. equivalent to
    // trait Negate2[-T] {

    //   type In >: TypeSub[T] <: TypeSub[Any]
    //   def apply(x: In): x.Type
    // }

    // Unlike `(x: { type Type <: T }) => x.Type`, the structural encoding is contravariant in `T` directly.
    def narrow(value: Negate[Any]): Negate[Boolean] = value

    // Textbook Ghelli-Pierce bound `θ = ∀(X <: Top). ¬(∀(Y <: X). ¬Y)`.
    type ExpandingBound = {
      def apply(x: TypeSub[Any]): Negate[{ def apply(y: TypeSub[x.Type]): Negate[y.Type] }]
    }

    // In full F<: / DSub, checking `x0.Type <: ∀(X1 <: x0.Type). ¬X1` under `x0.Type <: ExpandingBound`
    // introduces `x1.Type <: x0.Type` and reduces to `x1.Type <: ∀(X2 <: x1.Type). ¬X2`, diverging.
    // Scala 3 instead retains the wider LHS parameter `x: TypeSub[Any]` when comparing dependent `apply` methods.

    // Uncommenting the definition below triggers "Type mismatch" in Scala 3.10.0:
    // def expandingSubtyping(x0: TypeSub[ExpandingBound])(value: x0.Type): {
    //   def apply(x1: TypeSub[x0.Type]): Negate[x1.Type]
    // } = value

    trait HasX0 {
      val x0: TypeSub[ExpandingBound]

      type ExpandingBoundTarget = {
        def apply(x1: TypeSub[x0.Type]): Negate[x1.Type]
      }

      // Ditto
      // def expandingSubtyping(value: x0.Type): ExpandingBoundTarget = value
      // summon[x0.Type <:< ExpandingBoundTarget]
    }
  }

  object Dual {

    type Negate[-T] = {

      type In >: TypeSub[T] <: TypeSub[Any] // This should be Max[TypeSub[?]], but Scala doesn't have it.
      val x: In
      type Out <: x.Type
      def result: Out
    }

    // Unlike `(x: { type Type <: T }) => x.Type`, the structural encoding is contravariant in `T` directly.
    def narrow(value: Negate[Any]): Negate[Boolean] = value

    // Textbook Ghelli-Pierce bound `θ = ∀(X <: Top). ¬(∀(Y <: X). ¬Y)`.
    type ExpandingBound = {

      type In >: TypeSub[Any] <: TypeSub[Any]
      val x: In

      type Out <: Negate[{
        type In >: TypeSub[x.Type] <: TypeSub[Any]
        val y: In
        type Out <: Negate[y.Type]
      }]
    }

    // Uncommenting the definition below triggers "Type mismatch" in Scala 3.10.0:
    // def expandingSubtyping(x0: TypeSub[ExpandingBound])(value: x0.Type): {
    //   def apply(x1: TypeSub[x0.Type]): Negate[x1.Type]
    // } = value

    trait HasX0 {
      val x0: TypeSub[ExpandingBound]

      type ExpandingBoundTarget = {
        def apply(x1: TypeSub[x0.Type]): Negate[x1.Type]
      }

      // Ditto
      // def expandingSubtyping(value: x0.Type): ExpandingBoundTarget = value
      // summon[x0.Type <:< ExpandingBoundTarget]
    }
  }
}
