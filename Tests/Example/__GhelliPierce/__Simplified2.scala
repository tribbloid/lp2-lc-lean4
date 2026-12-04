package Example.__GhelliPierce

/* Simplification of [[__GhelliPierceSimplified]] using a nominal contravariant `Negate1` trait. */
object __GhelliPierceSimplified2 {

  import Example.Preamble.*

  object Basic {

    trait Negate1[-T] {}

    type Negate2[-T] = Negate1[T] {
      type Apply[Y <: T] <: Negate1[Y]
    }

    // Textbook Ghelli-Pierce bound `θ = ∀(X <: Top). ¬(∀(Y <: X). ¬Y)`.
    type Negate3[-T] = Negate1[T] {
      type Apply[X <: T] <: Negate1[Negate2[X]]
    }
    type ExpandingBound = Negate3[Any]

  }
  object Elaborated {
    import Basic.*
    import scala.compiletime.testing.typeChecks

    // Proving target fails in Scala 3: comparing `Apply` upper bounds retains the wider LHS
    // parameter `X <: Any` rather than introducing `T1 <: ExpandingBound`, so
    // `Negate1[Negate2[X]] <:< Negate1[X]` reduces to `X <:< Negate2[X]` and fails at `Any <:< Negate1[X]`.
    val _: false = typeChecks("summon[ExpandingBound <:< Negate2[ExpandingBound]]")

    {
      case class Step[T0 <: ExpandingBound]() {
        // [1] T0 <:< Negate2[T0]
        summon[T0 <:< ExpandingBound] // [2]
        // [3] ExpandingBound <:< Negate2[T0]

        // Parent `Negate1` check (also matching the contravariant `Apply` parameter-bound check).
        summon[ExpandingBound <:< Negate1[Any]] // [4]
        summon[Negate2[T0] <:< Negate1[T0]] // [5]
        summon[Negate1[Any] <:< Negate1[T0]] // [6]
        summon[Any >:> T0] // [7]

        // Under full F<:, introduce fresh `T1 <: T0` and compare `Apply[T1]` upper bounds.
        type T1 <: T0
        summon[T1 <:< T0] // [8]

        val lhs: ExpandingBound = ???
        val rhs: Negate2[T0] = ???

        summon[lhs.Apply[T1] <:< Negate1[Negate2[T1]]] // [9]
        summon[rhs.Apply[T1] <:< Negate1[T1]] // [10]
        // [11] Negate1[Negate2[T1]] <:< Negate1[T1] <-- Scala3 has a bug/weakness that only compares `Negate1[Negate2[Any]] <:< Negate1[Any]` => `Negate2[Any] >:> Any` => False, real Ghelli-Pierce counterexample is more rigorous than this
        // [12] T1 <:< Negate2[T1] (by contravariance of `trait Negate1[-T]`)
      }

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
