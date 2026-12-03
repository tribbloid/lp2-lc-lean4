package Example

/* simplificationn of [[__GhelliPierceSimplified]] */
object __GhelliPierceSimplified2 {

  import Preamble.*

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

    // Proving target succeeds in Scala 3 for two reasons:
    // 1. Comparing `Apply` upper bounds substitutes the RHS parameter `Y <: ExpandingBound` with the
    //    wider LHS parameter `X <: Any`, so the contravariant check `X <:< Negate2[X]` fails
    //    immediately at `Any <:< AnyRef` without entering the full F<: infinite loop.
    // 2. `Negate1[-T] = AnyRef {}` is a transparent alias whose RHS ignores `T`: once the argument
    //    check `X <:< Negate2[X]` fails, Scala 3 falls back to dealiasing both `Negate1[...]`
    //    applications to `AnyRef`, reducing the check to `AnyRef <:< AnyRef`.
    // Implication-solving DAG for steps [1]–[13]: `__GhelliPierceSimplified2.md`.
    summon[ExpandingBound <:< Negate2[ExpandingBound]] // [1]

  }
}
