package Example.__BCD

// object Counterexample {
//   import Example.Preamble.*

//   // mixing function

//   trait X1
//   trait X2

//   type Fn1 = DepFn[X1] { def apply(x: X1): X1 }
//   type Fn2 = DepFn[X2] { def apply(x: X2): X2 }

//   type Fn12 = Fn1 & Fn2

//   type ID = DepFn[Any] { def apply(x: Any): x.type }

//   summon[Fn1 >:> ID]
//   summon[Fn2 >:> ID]
//   summon[Fn12 >:> ID]

//   type Fn12BCD = DepFn[X1 | X2] { def apply(x: X1 | X2): X1 & X2 }

//   summon[Fn1 >:> Fn12BCD]
//   summon[Fn2 >:> Fn12BCD]
//   summon[Fn12 <:< Fn12BCD]
//   summon[Fn12 >:> Fn12BCD]

//   summon[Fn12BCD <:< ID]
//   summon[Fn12BCD >:> ID]
// }

object Counterexample {

  /**
    * ```
    * flowchart TB
    *  n1("Int => Int")
    *  n1_2("String => String")
    *  n2("(x: Int | String) =><br>x.type")
    *  n3("(Int | String) =><br>(Int & String)")
    *  n4("(Int => Int) &<br>(String => String)")
    *
    *  n2 --> n3
    *  n4 --> n1
    *  n4 --> n1_2
    *  n2 --> n4
    *  n3 --> n4
    *
    * %% graph:positions {"n1":{"x":144,"y":132},"n1_2":{"x":420,"y":132},"n2":{"x":180,"y":612},"n3":{"x":396,"y":480},"n4":{"x":276,"y":300}}
    *
    * ```
    */

  import Example.Preamble.*

  trait Fn1 extends DepFn[Int] { def apply(x: Int): Int }
  trait Fn2 extends DepFn[String] { def apply(x: String): String }

  trait Sub1 extends Fn1 with Fn2 {

    def appl(x: Int | String): x.type = ???
  }

  trait DFn2 extends Fn1 with Fn2 {

    def appl(x: Int | String): Int & String = ???
  }
}
