package Example

object Conjecture {

  object Subtyping {

    /* Combine bounds on the same member by joining the lower bounds and meeting the upper bounds */
    def tighten[L1, L2, U1 >: L1 | L2, U2 >: L1 | L2]: Unit = {
      type A = { type Type >: L1 <: U1 } & { type Type >: L2 <: U2 }
      type B = { type Type >: L1 | L2 <: U1 & U2 }
      summon[A <:< B]
      summon[B <:< A]
      summon[A =:= B]
    }
  }
}
