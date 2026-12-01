package Example

object Preamble {

  type >:>[+B, -A] = A <:< B

  trait DepFn[-T] extends Function1[T, Any] {

    type In >: T
    def apply(x: T): Any
  }

  object DepFn {

    // invariant helper class for deriving the upper bound of DepFn
    case class MinOf[T](self: DepFn[T]) {

      type In = T
    }

    case class MaxOf[T](self: DepFn[T]) {

      type In = Any
    }
  }

  trait PolyFn[-T] {

    type In >: T
    def apply[TT <: In](x: TT): Any
  }
}
