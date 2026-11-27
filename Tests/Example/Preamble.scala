package Example

object Preamble {

  type >:>[+B, -A] = A <:< B

  trait DepFn[-T] extends Function1[T, Any] {

    type In >: T
    def apply(x: T): Any
  }
}
