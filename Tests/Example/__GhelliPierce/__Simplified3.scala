package Example.__GhelliPierce

/* Simplification of [[__GhelliPierceSimplified2]] using a nominal `F` and a bounded output type lambda. */
object __GhelliPierceSimplified3 {

  import Example.Preamble.*

  object Basic {

    trait F[-T]

    trait G0[-I, +O[T <: I]] extends F[I]

    type G[-T] = G0[T, [X <: T] =>> F[X]]

    type FG[+T] = F[G[T]]

    type H[-T] = G0[T, FG]

    // F3[Any] models the Ghelli-Pierce expanding bound `θ = ∀(X <: Top). ¬(∀(Y <: X). ¬Y)`.

  }
  object Elaborated {
    import Basic.*
    import scala.compiletime.testing.typeChecks

    val _: false = typeChecks("summon[F3[Any] <:< G[F3[Any]]]")

    case class Step[T0 <: H[Any]]() {
      // [1] T0 <:< G[T0]
      summon[T0 <:< H[Any]] // [2]
      // [3] F3[Any] <:< G[T0]

      // Contravariance of I discharges the input comparison.
      summon[T0 <:< Any] // [4]
      summon[H[Any] <:< G0[T0, FG]] // [5]

      // Scala compares the output bodies under the left binder X <: Any.
      val _: false = typeChecks("summon[G0[T0, FG] <:< G[T0]]") // [6]

      // [7] FG <:< ([X <: T0] =>> F[X])
      // The full F<: rule opens both bodies at the right-hand bound.
      type T1 <: T0
      summon[T1 <:< T0] // [8]
      // [9] FG[T1] <:< F[T1]
      // [10] T1 <:< G[T1], by contravariance of F. This repeats goal [1].
    }

    object x0 extends Step[H[Any]]()
    object x1 extends Step[x0.T1]()

    // Following the upper bounds returns to the original left-hand side.
    summon[x1.T1 <:< H[Any]]
  }
}
