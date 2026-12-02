package Example

object __GhelliPierceSimplified2 {

  import Preamble.*

  object Basic {

    type Negate1[-T] = AnyRef {}

    type Negate2[-T] = AnyRef {
      type Apply[Y <: T] <: Negate1[Y]
    }

    // Textbook Ghelli-Pierce bound `θ = ∀(X <: Top). ¬(∀(Y <: X). ¬Y)`.
    type Negate3[-T] = AnyRef {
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
    // TODO: Draw a new mermaid diagram in `__GhelliPierceSimplified2.md` to show the implication
    // solving process, in the same style as `__GhelliPierceCounterexample.md`.
    summon[ExpandingBound <:< Negate2[ExpandingBound]] // [1]

    def step(): Unit = {
      // Higher-kinded subtyping witness for comparing `Apply` upper-bound type lambdas.
      sealed abstract class <::<[-A <: AnyKind, +B <: AnyKind]
      given reflHK[A <: AnyKind]: (A <::< A) = new (A <::< A) {}

      val lhs: ExpandingBound = ???
      val rhs: Negate2[ExpandingBound] = ???

      // Structural refinement check for `ExpandingBound <:< Negate2[ExpandingBound]`:
      // parent `AnyRef` check [2] and `Apply` member upper-bound checks [3]–[5].
      summon[ExpandingBound <:< AnyRef] // [2]
      summon[lhs.Apply <::< ([X] =>> Negate1[Negate2[X]])] // [3]
      summon[rhs.Apply <::< ([Y <: ExpandingBound] =>> Negate1[Y])] // [4]
      summon[([X] =>> Negate1[Negate2[X]]) <::< ([Y <: ExpandingBound] =>> Negate1[Y])] // [5]

      // [5] checks parameter bounds contravariantly ([6]) and substitutes `Y` with LHS `X <: Any` ([7])
      // rather than introducing a fresh `T1 <: ExpandingBound` under full F<: subtyping.
      summon[Any >:> ExpandingBound] // [6]

      def body[X]: Unit = {
        summon[X <:< Any] // [7]
        summon[Negate1[Negate2[X]] <:< Negate1[X]] // [8]

        // [8] first tries `Negate1`'s contravariant argument (`X <:< Negate2[X]`):
        // `X` promotes to `Any` ([7]) while `Negate2[X]` requires `AnyRef` ([10]), failing at [11] without looping.
        val argSubgoalFails: false = typeChecks("summon[X <:< Negate2[X]]") // [9]
        summon[Negate2[X] <:< AnyRef] // [10]
        val parentCheckFails: false = typeChecks("summon[Any <:< AnyRef]") // [11]

        // After [9] fails, Scala 3 falls back to dealiasing `Negate1[-T] = AnyRef {}` on the RHS ([12])
        // and LHS ([13]), closing [8] via `AnyRef <:< AnyRef` and proving [1].
        summon[AnyRef <:< Negate1[X]] // [12]
        summon[Negate1[Negate2[X]] <:< AnyRef] // [13]
      }
    }
  }
}
