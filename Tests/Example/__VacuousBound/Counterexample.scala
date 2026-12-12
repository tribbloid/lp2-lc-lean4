package Example.__AdHocBound

/**
  * In Scala 3, type bounds are non-transitive (doesn't form a poset/semilattice), broken by ad-hoc bounds in lambda or
  * self binder.
  *
  * This is a design flaw: type bounds should always form a coherent semilattice, even if the binding input is vacuous.
  * Not admitting bound from vacuous binder will cause many design patterns to be impossible.
  */
object Counterexample {

  import Example.Preamble.*
  import scala.compiletime.testing.typeChecks

  trait HasType {
    type Type
  }

  type Lower = HasType { type Type = Boolean }
  type Upper = HasType { type Type = String }
  trait Bad extends HasType { type Type >: Lower <: Upper }

  trait Case0 extends Bad {

    summon[Lower <:< Type]
    summon[Type <:< Upper]
    val lowerToUpper: false = typeChecks("summon[Lower <:< Upper]")
    // summon[Lower <:< Upper] // most simple non-transitivity.
  }

  trait Case1 {

    val bad: Bad = ???

    type DepA = DepFn[Upper] { def apply(y: Upper): Unit }
    type DepB = DepFn[bad.Type] { def apply(y: bad.Type): Unit }
    type DepC = DepFn[Lower] { def apply(y: Lower): Unit }

    summon[DepA <:< DepB]
    summon[DepB <:< DepC]
    val depAToC: false = typeChecks("summon[DepA <:< DepC]")
    // summon[DepA <:< DepC] // this should succeed and preserve implication transitivity, as `val bad` automatically imports all its declared bounds in scope
  }

  object Case2 {

    type DepA = DepFn[Bad] { def apply(x: Bad): DepFn[Upper] { def apply(y: Upper): Unit } }
    type DepB = DepFn[Bad] { def apply(x: Bad): DepFn[x.Type] { def apply(y: x.Type): Unit } }
    type DepC = DepFn[Bad] { def apply(x: Bad): DepFn[Lower] { def apply(y: Lower): Unit } }

    summon[DepA <:< DepB]
    summon[DepB <:< DepC]
    val depAToC: false = typeChecks("summon[DepA <:< DepC]")
    // summon[DepA <:< DepC] // this is more intricate: when comparing dependent output types, we automatically assumes that all `x:Bad` are the same, making Case2 identical to Case1.
  }

}
