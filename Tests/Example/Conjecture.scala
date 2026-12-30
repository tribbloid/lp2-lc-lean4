package Example

object Conjecture {

  import scala.compiletime.testing.typeChecks

  import Preamble.DepFn

  type Member[-S, +U] = { type Only >: S <: U }

  type Callable[-A, +R] = DepFn[A] & (A => R)

  object Subtyping {

    /* Every type is a subtype of itself */
    def reflexive[T] = summon[T <:< T]

    /* Chain the bounds S <: T and T <: U through T */
    def transitive[U, T <: U, S <: T] = summon[S <:< U]

    /* Every type is a subtype of Any */
    def top[T] = summon[T <:< Any]

    /* Nothing is a subtype of every type */
    def bottom[T] = summon[Nothing <:< T]

    /* Project the left component of an intersection */
    def andLeft[S, T] = summon[(S & T) <:< S]

    /* Project the right component of an intersection */
    def andRight[S, T] = summon[(S & T) <:< T]

    /* A common subtype of T and U is a subtype of their intersection */
    def andIntroduction[S, T >: S, U >: S] = summon[S <:< (T & U)]

    /* Inject the left alternative into a union */
    def orLeft[S, T] = summon[S <:< (S | T)]

    /* Inject the right alternative into a union */
    def orRight[S, T] = summon[T <:< (S | T)]

    /* A common supertype of S and T is a supertype of their union */
    def orElimination[U, S <: U, T <: U] = summon[(S | T) <:< U]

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

    /* Compare inputs contravariantly and dependent outputs covariantly */
    def function[S, T <: S, R >: S] =
      summon[(DepFn[S] { def apply(p: S): p.type }) <:< (DepFn[T] { def apply(p: T): R })]

    /* Scala retains the wider source parameter in structural subtyping rather than narrowing it to T. */
    private val narrowedFunctionSubtyping: false = typeChecks(
      "def narrow[S, T <: S] = summon[(DepFn[S] { def apply(p: S): p.type }) <:< (DepFn[T] { def apply(p: T): T })]"
    )

    /* The declared lower bound is a subtype of p.Only */
    def selectionLower[S, U](p: Member[S, U]) = summon[S <:< p.Only]

    /* The selected type p.Only is a subtype of its declared upper bound */
    def selectionUpper[S, U](p: Member[S, U]) = summon[p.Only <:< U]

    /* A singleton type is a subtype of any type of its pure expression */
    def singleton[S](p: S) = summon[p.type <:< S]

    /* x and y select the same type because both alias p. Sharing a scope and bounds alone is insufficient. */
    def selectionAlias[S, U](p: Member[S, U])(x: p.type, y: p.type) = summon[x.Only =:= y.Only]

    private val unrelatedSelections: false = typeChecks(
      "def transport(x: { type Only })(y: { type Only })(a: x.Only): y.Only = a"
    )
  }

  object PureTyping {

    /* The captured variable p retains its type inside the nested function */
    def variable[T](p: T): () => T = () => p

    /* The payload b has the chosen literal type TLit */
    def literal[TLit](b: TLit): TLit = b

    /* Scala checks the body when the literal declares its dependent result. */
    def function[L, U]: DepFn[Member[L, U]] { def apply(p: Member[L, U]): p.Only => U } =
      new DepFn[Member[L, U]] {
        def apply(p: Member[L, U]): p.Only => U = x => x
      }

    private val identity: (x: Boolean) => x.type = x => x
    private val wrongBody: false = typeChecks("val bad: (x: Boolean) => x.type = x => true")

    /* An unused parameter still needs a valid type. Here `x.type` is valid, but `x.Only` is undefined. */
    private def ignore(f: (x: Boolean) => x.type): Boolean = true
    private val missingMember: false = typeChecks("def ignore(f: (x: Boolean) => x.Only): Boolean = true")

    /* The primitive must produce its declared result for every literal input */
    def primitiveFunction[TLit](op: (p: TLit) => p.type): DepFn[TLit] { def apply(p: TLit): p.type } =
      new DepFn[TLit] {
        def apply(p: TLit): p.type = op(p)
      }

    /* A type alias fixes both member bounds to T */
    def onlyTypeDefinition[T]: Member[T, T] = new { type Only = T }

    /* A typed pure expression has its own singleton type */
    def singleton[S](p: S): p.type = p

    /* Widen a stable path from S to T */
    def subsumption[S, T >: S](p: S): T = p
  }

  object Typing {

    /* Lift a typed stable expression to a term of the same type */
    def pure[T](p: T): T = p

    /* Apply the callee e of type F to a and return the call result R */
    def apply[A, R, F <: Callable[A, R]](e: F, a: A): R = e(a)

    /* Evaluate the delayed expression e to obtain a value of type T */
    def skip[T](e: => T): T = e

    /* Widen the result of an expression from S to T */
    def subsumption[S, T >: S](e: => S): T = e
  }

  object Call {

    /* Substitute the stable argument p into the dependent result type */
    def pure[L, U](
        p: Member[L, U],
        f: DepFn[Member[L, U]] { def apply(x: Member[L, U]): x.Only }
    ): p.Only =
      f(p)

    /* Evaluate a once. Widen the dependent result under the actual argument type so no local reference escapes. */
    def avoid[L1, U1, L2 >: L1, U2 <: U1](
        a: => Member[L2, U2],
        f: DepFn[Member[L1, U1]] { def apply(p: Member[L1, U1]): p.Only }
    ): U2 = {
      val x: Member[L2, U2] = a
      val result: x.Only = f(x)
      result
    }

    /* Call a callee of type F through its supertype G */
    def subsumption[A, R, G <: Callable[A, R], F <: G](f: F, a: A): R = (f: G)(a)

    /* Both branches accept the argument, so the result satisfies both result types */
    def and[A, S, T, F <: Callable[A, S], G <: Callable[A, T]](f: F & G, a: A): S & T = f(a)

    /* Both alternatives must accept the argument, and either result type is possible */
    def or[A, S, T, F <: Callable[A, S], G <: Callable[A, T]](f: F | G, a: A): S | T =
      (f: Callable[A, S | T])(a)
  }
}
