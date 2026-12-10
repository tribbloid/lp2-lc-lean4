package Example.__BCD

/**
  * this examples demonstrates that dependent Pi types cannot be merged using BCD (Barendregt–Coppo–Dezani) rule of
  * distributivity
  *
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
object Counterexample {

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
