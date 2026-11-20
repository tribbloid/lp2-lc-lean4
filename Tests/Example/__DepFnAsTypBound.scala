package Example

object __DepFnAsTypBound {
  /*
  Dependent Function may be subsumed into structural type definition

  In particular, structural type with members depending on each other can be perceived as a Dependent Function with multiple execution orders
   */

  // by default, Scala dependent arrow notation `=>` are invariant to input types, this is a compromise for backward compatibility.
  type NotDepId1[T] = (x: T) => x.type

  type NotDepId2 = [T] =>> ((x: T) => x.type)

  // ... to avoid this, declare it as a structural type instead.
  type DepId1[-T] = { def apply(x: T): x.type }

  trait DepId2[-T] {
    def apply(x: T): x.type
  }

  /* In the following examples, each dependent function is converted into a structural type with 2 types `In`/`Out`
  - `In` is always contravariant
  - `Out` may depends on `In`
   */
  private object Example1 {

    type Id[-T] = { def apply(x: T): x.type }

    trait Id2[-T] {
      type In >: T
      def apply(x: In): x.type
    }

    trait Id3[-T] {
      type In >: T
      val x: In
      type Out <: x.type
      def result: Out = ???
    }

    type Id4[-T] = {
      type In >: T
      val x: In
      type Out <: x.type
      def result: Out
    }
  }

  private object Example2 {
    type TypeSub[+T] = { type Type <: T }

    trait Foo[-Z] { self: TypeSub[Z] =>
      val y: self.Type

      type K = self.Type
    }

    // Structural encoding of F<: negation `∀(X <: T). X`, following `__DepFnRemark`.
    type Negate[-T] = { def apply(x: TypeSub[T]): x.Type }

    type Largest = { def apply(x: TypeSub[Nothing]): Any }
    type Smallest = { def apply(x: Any): Nothing }

    def section[T]: Unit = {

      summon[Negate[T] <:< Largest]
      summon[Smallest <:< Negate[T]]
    }

    private object subsumed {

      // .. equivalent to
      trait Negate2[-T] {
        // opaque type _In = TypeSub[T]
        type In >: TypeSub[T]
        def apply(x: TypeSub[T]): x.Type
      }

      // type Negate3Result[+T] = {
      //   // opaque type _In = TypeSub[T]
      //   type In <: TypeSub[T]
      //   val x: In
      //   type Out = x.Type
      //   def result: Out
      // }

      // type Negate3[-T] = {
      //   def apply(x: )
      // }

      // type Negate3[-T] = {
      //   // opaque type _In = TypeSub[T]
      //   type In >: TypeSub[T]
      //   def set(x: In): Unit

      //   // val x: TypeSub[T]
      //   type Out = x.Type
      //   def result: Out
      // }

      // type Largest = {
      //   type In >: TypeSub[Nothing]
      //   type Out <: Any
      // }
      // type Smallest = {
      //   type In >: TypeSub[Any]
      //   type Out <: Nothing
      //   def apply(x: TypeSub[Any]): Out
      // }

      // def section[T]: Unit = {
      //   summon[Negate3[T] <:< Largest]
      //   summon[Smallest <:< Negate3[T]]
      // }
    }

    // trait Negate2Out[-T] {
    //   type In >: TypeSub[T]

    //   trait Inner {

    //     // TODO: we have a missing link here
    //     opaque type

    //     type _In >: Negate2Out.this.In <: TypeSub[T]
    //     def apply(x: _In): x.Type
    //   }
    // }

    // trait Gen3 {

    //   type T
    //   type In = TypeSub[T]

    //   trait Negate3 {

    //     // type In <: TypeSub[T]
    //     val x: Gen3.this.In
    //     type Out = x.Type
    //     def result: Out = ???
    //   }
    // }

    // trait Negate3[-T] {

    //   type In >: TypeSub[T]

    // }

    // trait Negate3Inner[+T] {

    //   // type In <: TypeSub[T]
    //   val x: TypeSub[T]
    //   type Out = x.Type
    //   def result: Out = ???
    // }

    // trait Gen3 {

    //   type T

    //   trait Neg3 {

    //     type In >: T

    //     case class Ext(x: In) {

    //       type Out = x.Type
    //       def result: Out = ???

    //     }
    //   }
    // }

    // class Neg3[-T](x: TypeSub[T]) {

    //   type Out = x.Type
    //   def result: Out = ???
    // }

    // trait Negate3Outer[-T] {

    //   // type In_\/ = TypeSub[T]
    //   type In >: TypeSub[T]

    //   trait Negate3Inner {

    //     val x: Negate3Outer.this.In_\/
    //     type Out = x.Type
    //     def result: Out = ???
    //   }
    // }

    // type Largest3 = {

    //   type In >: TypeSub[Nothing]
    //   type Out <: Any
    // }

    // type Smallest3 = {

    //   type In >: Any
    //   type Out <: Nothing
    // }

    // def prove3[T]: Unit = {

    //   summon[Negate3[T] <:< Largest3]
    //   summon[Smallest3 <:< Negate3[T]]
    // }

    trait Gen {
      type TU
      type T <: TU

      trait Negate4 {

        type In >: TypeSub[T] <: TypeSub[Any]
        val x: In
        type Out = x.Type
        def result: Out = ???
      }
    }
  }
}
