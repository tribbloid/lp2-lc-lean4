package Example

/* Simplification of [[__GhelliPierceSimplified]] using a nominal contravariant `Negate1` trait. */
object __GhelliPierceSimplified3 {

  import Preamble.*

  object Basic {

    trait F[-T]

    trait G0[-I, +O[T]] extends F[I]

    type G[T] = G0[T, F]

    type FG[+T] = F[G[T]]

    type F3[-T] = G0[T, FG]

    // Textbook Ghelli-Pierce bound `θ = ∀(X <: Top). ¬(∀(Y <: X). ¬Y)`.
    // type ExpandingBound = F3[Any]

  }
  object Elaborated {
    import Basic.*
    import scala.compiletime.testing.typeChecks

    val _: false = typeChecks("summon[F3[Any] <:< G[F3[Any]]]")
  }
}
