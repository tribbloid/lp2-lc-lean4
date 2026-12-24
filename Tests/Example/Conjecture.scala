package Example

object Conjecture {

  import Preamble.DepFn

  type Member[-S, +U] = { type Type >: S <: U }

  type Callable[-A, +R] = DepFn[A] & (A => R)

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
    def member[T, S >: T, A, B >: A] = summon[Member[S, A] <:< Member[T, B]]

    /* Combine bounds on the same member by joining the lower bounds and meeting the upper bounds */
    def tighten[`L₁`, `L₂`, `U₁`, `U₂`] = {
      type A = Member[`L₁`, `U₁`] & Member[`L₂`, `U₂`]
      type B = Member[`L₁` | `L₂`, `U₁` & `U₂`]
      summon[A <:< B]
      summon[B <:< A]
      summon[A =:= B]
    }

    // TODO: D_<> doesn't have type constructor, so this feature is strictly forbidden
    /* Compare inputs contravariantly, then compare dependent results at the target input type */
    def fn[S, T <: S, D[_ <: S], other[X <: T] >: D[X]] =
      implicitly[(DepFn[S] { def apply(p: S): D[p.type] }) <:< (DepFn[T] { def apply(p: T): other[p.type] })]

    /* The declared lower bound is a subtype of p.Type */
    def selLower[S, U](p: Member[S, U]) = summon[S <:< p.Type]

    /* The selected type p.Type is a subtype of its declared upper bound */
    def selUpper[S, U](p: Member[S, U]) = summon[p.Type <:< U]

    /* Two aliases can exchange their selected types in either direction. */
    def selectionAlias[S, U](p: Member[S, U])(x: p.type, y: p.type) = summon[x.Type =:= y.Type]

    private val unrelatedSelections: false = scala.compiletime.testing.typeChecks(
      "def transport(x: { type Type })(y: { type Type })(a: x.Type): y.Type = a"
    )
  }

  object PureTyping {

    /* The captured variable p retains its type inside the nested function */
    def `var`[T](p: T): () => T = () => p

    /* The payload b has the chosen literal type TLit */
    def lit[TLit](b: TLit): TLit = b

    /* Check the body at the bound argument's singleton type p.type, with result D[p.type] */
    def fn[S, D[_ <: S]](body: [P <: S] => P => D[P]): DepFn[S] { def apply(p: S): D[p.type] } =
      new DepFn[S] {
        def apply(p: S): D[p.type] = body[p.type](p)
      }

    /* The primitive must produce its declared result for every literal input */
    def fnPrimitive[TLit, D[_ <: TLit]](op: [P <: TLit] => P => D[P]): DepFn[TLit] { def apply(p: TLit): D[p.type] } =
      fn[TLit, D](op)

    /* A type alias fixes both member bounds to T */
    def onlyTypeDef[T]: Member[T, T] = new { type Type = T }

    /* Widen a stable path from S to T */
    def sub[S, T >: S](p: S): T = p
  }

  object Call {

    /* Substitute the stable argument p into the dependent result type */
    def pure[S, D[_ <: S], R](p: S, f: DepFn[S] { def apply(x: S): D[x.type] })(
        using
        inst: D[p.type] =:= R
    ): R =
      inst(f(p))

    /* Evaluate a once. Widen the dependent result under A so only R escapes the local scope. */
    def avoid[S, A <: S, R, D[_ <: S], wide[X <: A] >: D[X] <: R](
        a: => A,
        f: DepFn[S] { def apply(p: S): D[p.type] }
    ): R = {
      val x = a
      val result: wide[x.type] = f(x)
      result
    }

    /* Call a callee of type F through its supertype G */
    def sub[A, R, G <: Callable[A, R], F <: G](f: F, a: A): R = (f: G)(a)

    /* Both branches accept the argument, so the result satisfies both result types */
    def and[A, S, T, F <: Callable[A, S], G <: Callable[A, T]](f: F & G, a: A): S & T = f(a)

    /* Both alternatives must accept the argument, and either result type is possible */
    def or[A, S, T, F <: Callable[A, S], G <: Callable[A, T]](f: F | G, a: A): S | T =
      (f: Callable[A, S | T])(a)
  }

  object Typing {

    /* Use a stable expression as a term of the same type */
    def pure[T](p: T): T = p

    /* Apply the callee e of type F to a and return the call result R */
    def apply[A, R, F <: Callable[A, R]](e: F, a: A): R = e(a)

    /* Evaluate the delayed expression e to obtain a value of type T */
    def skip[T](e: => T): T = e

    /* Widen the result of an expression from S to T */
    def sub[S, T >: S](e: => S): T = e
  }
}
