package Example

/* Simplification of [[__GhelliPierceSimplified]] using a nominal contravariant `Negate1` trait. */
object __GhelliPierceSimplified3 {

  import Preamble.*

  object Basic {

    trait Negate1[-T] {}

    trait Negate2Proto[-I, +O] extends Negate1[I]

    type Negate2[-I] = Negate2Proto[I, Negate1[I]]

    type Negate3[-I] = Negate2Proto[I, Negate1[Negate2[I]]]

    // Textbook Ghelli-Pierce bound `θ = ∀(X <: Top). ¬(∀(Y <: X). ¬Y)`.
    type ExpandingBound = Negate3[Any]

  }
  object Elaborated {
    import Basic.*
    import scala.compiletime.testing.typeChecks

    // Proving target fails in Scala 3: comparing `Apply` upper bounds retains the wider LHS
    // parameter `X <: Any` rather than introducing `T1 <: ExpandingBound`, so
    // `Negate1[Negate2[X]] <:< Negate1[X]` reduces to `X <:< Negate2[X]` and fails at `Any <:< Negate1[X]`.
    val _: false = typeChecks("summon[ExpandingBound <:< Negate2[ExpandingBound]]")

  }
}
