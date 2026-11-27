package Example

object __DepFnAsTypBound {

  import Preamble.*

  /*
  Dependent Function may be subsumed into structural type definition

  In particular, structural type with members depending on each other can be perceived as a Dependent Function with multiple execution orders
   */

  // by default, Scala dependent arrow notation `=>` are invariant to input types, this is a compromise for backward compatibility.
  type NotDepId1[T] = (x: T) => x.type

  type NotDepId2 = [T] =>> ((x: T) => x.type)

  // ... to avoid this, declare it as a `DepFn` refinement instead.
  type DepId1[-T] = DepFn[T] { def apply(x: T): x.type }

  trait DepId2[-T] extends DepFn[T] {
    def apply(x: T): x.type
  }

  /* In the following examples, each dependent function is converted into a structural type with 2 types `In`/`Out`
  - `In` is always contravariant
  - `Out` may depends on `In`
   */
  private object Example1 {

    type Id[-T] = DepFn[T] { def apply(x: T): x.type }

    { // subsumed
      trait Applied[+X] {

        type Out <: X
        def out: Out
      }

      // .. equivalent form, unfortunately it cannot be converted to structural type despite totally compliant with DOT calculus
      trait Id2[-T] {
        type In >: T

        extension (x: In) {

          def out: x.type = x
        }
      }

      type Id3[-T] = {
        type In >: T

        def applied(x: In): Applied[In]
      }

      type Largest = {
        type In >: Nothing

        def applied(x: In): Applied[Any]
      }
      type Smallest = {
        type In >: Any

        def applied(x: In): Applied[Nothing]
      }

      def section[T]: Unit = {
        summon[Id3[T] <:< Largest]
        summon[Smallest <:< Id3[T]]
      }
    }: @scala.annotation.nowarn("id=E129")

  }

  private object DependentTest {

    trait S1 {
      type In
    }

    type GetIn = (x: S1) => x.In
  }

  private object Example2 {
    type TypeSub[+T] = { type Type <: T }

    // Structural encoding of F<: negation `∀(X <: T). X`.
    type Negate[-T] = DepFn[TypeSub[T]] { def apply(x: TypeSub[T]): x.Type }

    type Largest = DepFn[TypeSub[Nothing]] { def apply(x: TypeSub[Nothing]): Any }
    type Smallest = DepFn[Any] { def apply(x: Any): Nothing }

    def section[T]: Unit = {

      summon[Negate[T] <:< Largest]
      summon[Smallest <:< Negate[T]]
    }

    { // subsumed

      trait Applied[+T] {

        type Out <: T
        def out: Out
      }

      type Negate3[-T] = {
        // opaque type _In = TypeSub[T]
        type In >: TypeSub[T]

        def applied(x: TypeSub[T]): Applied[x.Type]
      }

      type Largest = {
        type In >: TypeSub[Nothing]

        def applied(x: TypeSub[Nothing]): Applied[Any]
      }
      type Smallest = {
        type In >: TypeSub[Any]

        def applied(x: TypeSub[Any]): Applied[Nothing]
      }

      def section[T]: Unit = {
        summon[Negate3[T] <:< Largest]
        summon[Smallest <:< Negate3[T]]
      }
    }: @scala.annotation.nowarn("id=E129")
  }
}
