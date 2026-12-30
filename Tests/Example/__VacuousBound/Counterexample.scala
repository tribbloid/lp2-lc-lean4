package Example.__AdHocBound

/**
  * In Scala 3, type bounds are non-transitive (doesn't form a poset/semilattice), broken by ad-hoc bounds in lambda or
  * self binder.
  *
  * This is a design flaw: type bounds should always form a coherent semilattice, even if the binding input is vacuous
  */
object Counterexample {

  import Example.Preamble.*
  import scala.compiletime.testing.typeChecks

  trait HasType {
    type Only
  }

  type Lower = HasType { type Only = Boolean }
  type Upper = HasType { type Only = String }
  trait Bad extends HasType { type Only >: Lower <: Upper }

  trait Case0 extends Bad {

    summon[Lower <:< Only]
    summon[Only <:< Upper]
    val lowerToUpper: false = typeChecks("summon[Lower <:< Upper]")
    // summon[Lower <:< Upper] // most simple non-transitivity.
  }

  trait Case1 {

    val bad: Bad = ???

    type DepA = DepFn[Upper] { def apply(y: Upper): Unit }
    type DepB = DepFn[bad.Only] { def apply(y: bad.Only): Unit }
    type DepC = DepFn[Lower] { def apply(y: Lower): Unit }

    summon[DepA <:< DepB]
    summon[DepB <:< DepC]
    val depAToC: false = typeChecks("summon[DepA <:< DepC]")
    // summon[DepA <:< DepC] // this should succeed and preserve implication transitivity, as `val bad` automatically imports all its declared bounds in scope
  }

  object Case2 {

    type DepA = DepFn[Bad] { def apply(x: Bad): DepFn[Upper] { def apply(y: Upper): Unit } }
    type DepB = DepFn[Bad] { def apply(x: Bad): DepFn[x.Only] { def apply(y: x.Only): Unit } }
    type DepC = DepFn[Bad] { def apply(x: Bad): DepFn[Lower] { def apply(y: Lower): Unit } }

    summon[DepA <:< DepB]
    summon[DepB <:< DepC]
    val depAToC: false = typeChecks("summon[DepA <:< DepC]")
    // summon[DepA <:< DepC] // this is more intricate: when comparing dependent output types, we automatically assumes that all `x:Bad` are the same, making Case2 identical to Case1.
  }

}
