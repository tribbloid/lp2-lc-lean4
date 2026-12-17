package Example

object Conjecture {

  import Preamble.DepFn

  type Member = { type Type }
  type AcceptsString = { type Type >: String }

  object Subtyping {

    /* Every type is a subtype of itself */
    def refl[T] = summon[T <:< T]

    /* Chain the bounds S <: T and T <: U through T */
    def trans[U, T <: U, S <: T] = summon[S <:< U]

    /* Every type is a subtype of Any */
    def top[T] = summon[T <:< Any]

    /* Nothing is a subtype of every type */
    def bot[T] = summon[Nothing <:< T]

    /* Project the left component of an intersection */
    def andLeft[S, T] = summon[(S & T) <:< S]

    /* Project the right component of an intersection */
    def andRight[S, T] = summon[(S & T) <:< T]

    /* A common subtype of T and U is a subtype of their intersection */
    def andIntro[S, T >: S, U >: S] = summon[S <:< (T & U)]

    /* Inject the left alternative into a union */
    def orLeft[S, T] = summon[S <:< (S | T)]

    /* Inject the right alternative into a union */
    def orRight[S, T] = summon[T <:< (S | T)]

    /* A common supertype of S and T is a supertype of their union */
    def orElim[U, S <: U, T <: U] = summon[(S | T) <:< U]

    /* Widen a member declaration by lowering its lower bound and raising its upper bound */
    def member[T, S >: T, A >: S, B >: A] =
      summon[{ type Type >: S <: A } <:< { type Type >: T <: B }]

    /* Combine bounds on the same member by joining the lower bounds and meeting the upper bounds */
    def tighten[L1, L2, U1 >: L1 | L2, U2 >: L1 | L2]: Unit = {
      type A = { type Type >: L1 <: U1 } & { type Type >: L2 <: U2 }
      type B = { type Type >: L1 | L2 <: U1 & U2 }
      summon[A <:< B]
      summon[B <:< A]
      summon[A =:= B]
    }

    /* Compare inputs contravariantly, then compare dependent results at the target input type */
    def fn = {
      type Source = DepFn[Member] { def apply(p: Member): p.Type & String }
      summon[Source <:< (DepFn[AcceptsString] { def apply(p: AcceptsString): p.Type })]
    }

    /* The declared lower bound is a subtype of p.Type */
    def selLower[S](p: { type Type >: S }) = summon[S <:< p.Type]

    /* The selected type p.Type is a subtype of its declared upper bound */
    def selUpper[U](p: { type Type <: U }) = summon[p.Type <:< U]
  }

  object PureTyping {

    /* The captured variable x retains its type inside the nested function */
    def `var`[T](x: T): Int => T = i => x

    /* A string literal has type String */
    val lit: String = "hello"

    /* The parameter p determines the input and result types of the inner function */
    object fn extends DepFn[Member] {
      def apply(p: Member): p.Type => p.Type = x => x
    }

    /* Boolean negation returns a Boolean for every Boolean input */
    val fnPrimitive: Boolean => Boolean = b => !b

    /* A type alias fixes both member bounds to String */
    val onlyTypeDef: { type Type = String } = new { type Type = String }

    /* Widen the member bounds while keeping a stable path for type selection */
    val sub: { type Type <: CharSequence } = onlyTypeDef
  }

  object Call {

    /* Substitute the stable argument p into the dependent result type */
    def pure(p: Member, f: DepFn[Member] { def apply(x: Member): x.Type }): p.Type = f(p)

    /* Widen the result to avoid referring to make(). The returned function accepts
       String because String is a lower bound of its input type x.Type. */
    def avoid(
        make: () => AcceptsString,
        f: DepFn[AcceptsString] { def apply(x: AcceptsString): x.Type => Int }
    ): String => Int = f(make())

    /* Use the intersection branch that accepts a String */
    def sub(f: (String => Int) & (Boolean => String)): Int = f("abc")

    /* Both branches accept the argument, so the result satisfies both result types */
    def and[A, B, S, T](f: (A => S) & (B => T), a: A & B): S & T = f(a)

    /* Both alternatives must accept the argument, and either result type is possible */
    def or[A, B, S, T](f: (A => S) | (B => T), a: A & B): S | T = f(a)
  }

  object Typing {

    /* Use a stable expression as a term of the same type */
    def pure[T](x: T): T = x

    /* The result of the first call has the input type required by the second */
    def apply[A](f: A => A, x: A): A = f(f(x))

    /* The upper bound of p.Type lets us pass x directly to a function expecting String */
    def skip(p: { type Type <: String })(x: p.Type, use: String => Int): Int = use(x)

    /* Widen the result of a call from String to CharSequence */
    def sub(f: Int => String): CharSequence = f(42)
  }
}
