package Example

import scala.{compiletime => TypeSub}

/**
  * Shared syntax fixtures for ordinary functions, structural type members, and dependent function types.
  */
object TrmDemo {

  import Preamble.*

  type Primitive = Boolean

  val vFalse: Boolean = false

  val vTrue: Boolean = true

  val primitiveIdFn: Boolean => Boolean =
    x => x

  val primitiveIdFnOnFalse: Boolean =
    primitiveIdFn(vFalse)

  val get1st: Boolean => Boolean => Boolean =
    x => _y => x

  val get2nd: Boolean => Boolean => Boolean =
    _x => y => y

  val get1stOnTuple: Boolean =
    get1st(vFalse)(vTrue)

  val get2ndOnTuple: Boolean =
    get2nd(vFalse)(vTrue)

  val primitiveTrueFn: Boolean => Boolean =
    _ => true

  val primitiveTrueFnOnFalse: Boolean =
    primitiveTrueFn(vFalse)

  val get1stOnFalse: Boolean => Boolean =
    get1st(vFalse)

  val higherOrderId: (Boolean => Boolean) => Boolean => Boolean =
    f => f

  val higherOrderApplication: Boolean =
    higherOrderId(primitiveIdFn)(vFalse)

  // Native Scala callbacks represent primitive operations; ordinary lambdas above represent source functions.
  val primitiveLiteralIdFn: Boolean => Boolean =
    identity[Boolean]

  val primitiveLiteralIdFnOnFalse: Boolean =
    primitiveLiteralIdFn(vFalse)

  val primitiveFirstFnOnTuple: Boolean = {
    val primitive: Boolean => Boolean => Boolean = get1st
    primitive(vFalse)(vTrue)
  }

  object Malformed {

    lazy val WrongTIn: Boolean =
      primitiveIdFn(primitiveIdFn.asInstanceOf[Boolean])

    lazy val ContainWrongTIn: Boolean =
      WrongTIn.asInstanceOf[Boolean => Boolean](vFalse)

    lazy val applyLit1: Boolean =
      vFalse.asInstanceOf[Boolean => Boolean](vTrue)

    lazy val applyLit2: Boolean =
      primitiveIdFn(vFalse).asInstanceOf[Boolean => Boolean](vTrue)

    lazy val applyLitToApplication: Boolean =
      vFalse.asInstanceOf[Boolean => Boolean](primitiveIdFnOnFalse)

    lazy val wrongNestedTIn: Boolean => Boolean =
      higherOrderId(get1st.asInstanceOf[Boolean => Boolean])

    lazy val primitiveLiteralIdFnOnFn: Boolean =
      primitiveLiteralIdFn(primitiveIdFn.asInstanceOf[Boolean])
  }

  // Casts expose the primitive callbacks' broken result contracts; all failures stay lazy.
  object Corrupted {

    lazy val corruptApplication: Boolean => Boolean = {
      val primitive: Boolean => (Boolean => Boolean) =
        x => x.asInstanceOf[Boolean => Boolean]
      primitive(vFalse)
    }

    lazy val corruptedCallee: Boolean =
      corruptApplication(vTrue)

    lazy val corruptedArgument: Boolean => Boolean =
      higherOrderId(corruptApplication)

    lazy val corruptedBody: Boolean => Boolean = {
      val fn: Boolean => (Boolean => Boolean) = _ => corruptApplication
      fn(vFalse)
    }

    lazy val illTypedPrimitiveResult: Boolean = {
      val primitive: Boolean => Boolean = _ => {
        val result: Boolean => Boolean =
          _ => "bad".asInstanceOf[String => Boolean]("bad")
        result.asInstanceOf[Boolean]
      }
      primitive(vFalse)
    }

    lazy val primitiveFnOnTuple: Boolean = {
      val primitive: Boolean => Boolean => Boolean =
        _ => _ => ValDemo.idFn.asInstanceOf[Boolean]
      primitive(vFalse)(vTrue)
    }
  }

  object InDSub {
    /* DSub examples use structural types with a single member named `Type` instead of nominal Scala classes.
     */

    val boolType: TypDemo.InDSub.boolType = new { type Type = Boolean }

    val fnType: TypDemo.InDSub.fnType = new { type Type = Boolean => Boolean }

    val boundedId: TypDemo.InDSub.boundedMember => TypDemo.InDSub.boundedMember =
      x => x

    val boundedApplication: TypDemo.InDSub.boundedMember =
      boundedId(boolType)

    val selectedId: TypDemo.InDSub.selectedBool => TypDemo.InDSub.selectedBool =
      x => x

    val selectedApplication: TypDemo.InDSub.selectedBool =
      selectedId(vFalse)

    val selectedFnId: TypDemo.InDSub.selectedFn => TypDemo.InDSub.selectedFn =
      f => f

    val selectedFnApplication: TypDemo.InDSub.selectedBool =
      selectedFnId(primitiveIdFn)(vTrue)

    val dependentId: TypDemo.InDSub.dependentId =
      x => value => value

    val dependentApplication: Boolean =
      dependentId(boolType)(vFalse)

    val dependentType: TypDemo.InDSub.dependentType =
      x => new { type Type = x.Type }

    val dependentTypeApplication: TypDemo.InDSub.boolType =
      dependentType(boolType)

    val dependentFnTypeApplication: TypDemo.InDSub.fnType =
      dependentType(fnType)

    val capturedId: TypDemo.InDSub.capturedId =
      x => _y => value => value

    val capturedApplication: Boolean =
      capturedId(boolType)(fnType)(vFalse)

    val capturedFnApplication: Boolean => Boolean =
      capturedId(fnType)(boolType)(primitiveIdFn)

    val boundedDependentId: TypDemo.InDSub.boundedDependentId =
      x => value => value

    val boundedDependentApplication: Boolean =
      boundedDependentId(boolType)(vTrue)

    object Malformed {

      private inline def checkTyping(inline code: String, inline expected: Boolean): Unit =
        inline if scala.compiletime.testing.typeChecks(code) != expected then
          scala.compiletime.error("The DSub example has an unexpected type-checking result.")

      checkTyping("boundedId(boolType); selectedId(vFalse); selectedFnId(primitiveIdFn)", true)

      lazy val applyTypeDef: Boolean =
        boolType.asInstanceOf[Boolean => Boolean](vFalse)

      checkTyping("boolType(vFalse)", false)

      lazy val wrongMember: TypDemo.InDSub.boundedMember =
        boundedId(new { type Type = Any }.asInstanceOf[TypDemo.InDSub.boundedMember])

      checkTyping("boundedId(new { type Type = Any })", false)

      lazy val wrongSelectedArgument: TypDemo.InDSub.selectedBool =
        selectedId(boolType.asInstanceOf[TypDemo.InDSub.selectedBool])

      checkTyping("selectedId(boolType)", false)

      lazy val wrongSelectedFnArgument: TypDemo.InDSub.selectedFn =
        selectedFnId(vFalse.asInstanceOf[TypDemo.InDSub.selectedFn])

      checkTyping("selectedFnId(vFalse)", false)

      lazy val wrongDependentArgument: Boolean =
        dependentId(boolType)(boolType.asInstanceOf[Boolean])

      checkTyping("dependentId(boolType)(boolType)", false)
    }

    /**
      * WARNING: All the following dependent function types/terms should use structural typing.
      *
      * The reason is explained in [[DepFnAsTypBound.Remark1]]
      */

    object Undecidable {

      /*  TODO: this contains specific example for DSub, DOT et al.
      what about the older undecidability example for System FSub, proposed by Pierce in the article:
        "Bounded quantification is undecidable"? Can this example be:
          - expressed as Scala code?
          - encoded in DSub and exhaust the inference fuel?
       */

      /* DONE: Add Scala examples illustrating undecidable subtyping.

        Use the bounded-quantification encoding in Hu and Lhotak, Sections 4.2-4.7:
          https://plg.uwaterloo.ca/~olhotak/pubs/1908.05294.pdf
        and the cyclic-subtyping example in Mackay et al., Section 3.4:
          https://www.cs.cmu.edu/~aldrich/papers/popl20-decidable-DOT.pdf
        Ghelli's nonterminating query is reproduced by Pierce in Section 6.2.3:
          https://www.cs.cmu.edu/~rwh/students/pierce.pdf

        Finite examples illustrate the mechanisms; the papers supply the undecidability proofs.
        Recursive Wyvern examples go beyond DSub and must be identified as such.
        Compiler rejection is acceptable; it does not itself prove undecidability.
       */

      import scala.compiletime.testing.typeChecks

      private type SelfSub[+T] = { type Self >: Nothing <: T }
      private type SelfSup[-T] = { type Self >: T <: Any }
      private trait Neg[-S] extends DepFn[S] { def apply(w: S): Nothing }
      private type StepFn[S, Step[_]] = DepFn[S] { def apply(v: S): Step[S] }
      private type DivergeFn[L, Step[_]] = DepFn[SelfSub[L]] { def apply(x0: SelfSub[L]): StepFn[x0.Self, Step] }

      // private object __AltForms1 {

      //   // Top type for objects carrying the single type member `Self`
      //   type Tag = SelfSub[Any]
      //   type Step[S] = DepFn[SelfSub[S]] { def apply(x1: SelfSub[S]): Neg[Loop[Tag]] }

      //   // Beyond pure DSub: Scala does not narrow dependent method parameter `u` from `Tag`,
      //   // so expansive contravariant inheritance via `Neg[-S]` and lower-bounded `SelfSup[U]`
      //   // is used to grow `{ type Self >: U <: Any }` on each double-negation unfolding.
      //   trait Loop[U] extends Neg[Neg[Loop[SelfSup[U]]]] {
      //     def apply(u: Tag): SelfSup[U]
      //   }

      //   // Checking `v: x0.Self` (bounded above by `Loop[Tag]`) against `Neg[Loop[Tag]]`
      //   // triggers "Recursion limit exceeded." during subtype checking.
      //   val divergeLower: DivergeFn[Loop[Tag], Step] = new DepFn[SelfSub[Loop[Tag]]] {
      //     def apply(x0: SelfSub[Loop[Tag]]): StepFn[x0.Self, Step] = new DepFn[x0.Self] {
      //       def apply(v: x0.Self): Step[x0.Self] = new DepFn[SelfSub[x0.Self]] {
      //         def apply(x1: SelfSub[x0.Self]): Neg[Loop[Tag]] = v
      //       }
      //     }
      //   }
      // }

      // private object __AltForms2 {

      //   type Tag = SelfSub[Any]
      //   type Step[S] = Neg[LoopUpper[S]]

      //   // Expansive contravariant inheritance using upper-bounded `SelfSub[U]`:
      //   trait LoopUpper[U] extends Neg[Step[SelfSub[U]]] {
      //     def apply(k: Step[SelfSub[U]]): Nothing
      //   }

      //   // Leaving `[U]` uninferred on `applyStep(v, v)` forces constraint solving for
      //   // `x0.Self <: LoopUpper[?U]` and `x0.Self <: Step[?U]`,
      //   // triggering "Recursion limit exceeded." during type inference and subtyping.
      //   private def applyStep[U](v: LoopUpper[U], w: Step[U]): Nothing = w(v)

      //   val divergeUpper: DivergeFn[LoopUpper[Tag], Step] = new DepFn[SelfSub[LoopUpper[Tag]]] {
      //     def apply(x0: SelfSub[LoopUpper[Tag]]): StepFn[x0.Self, Step] = new DepFn[x0.Self] {
      //       def apply(v: x0.Self): Step[x0.Self] = applyStep(v, v)
      //     }
      //   }
      // }

      // Bounded quantification selects x.Type from a structural member, as in Hu and Lhotak's encoding.
      type Negate[T] = (x: { type Type <: T }) => x.Type

      // Scala accepts an explicit adapter but rejects the direct dependent-function subtype comparison below.
      def narrowNegation1: Negate[Any] => Negate[Boolean] =
        value => { x => value(x) }

      def narrowNegation2(value: Negate[Any]): Negate[Boolean] = { x => value(x) }

      def narrowAccepted: false = typeChecks("""
      def narrow(value: Negate[Any]): Negate[Boolean] = value
      """)

      // Ghelli's finite bound contains nested quantification and contravariant occurrences of selected types.
      type ExpandingBound = (x: { type Type }) => Negate[(y: { type Type <: x.Type }) => Negate[y.Type]]

      // Full F<: subtype search repeats the query with x1.Type in place of x0.Type, under x1.Type <: x0.Type,
      // adding another binding each time. Scala 3.10.0 instead reports a type mismatch for this translation.
      val expandingSubtypingAccepted: false = typeChecks("""
      def expandingSubtyping(x0: { type Type <: ExpandingBound })(value: x0.Type): (x1: {
        type Type <: x0.Type
      }) => Negate[x1.Type] = value
      """)

      // Mackay et al., Section 3.4: direct self-reference, beyond DSub's nonrecursive objects.
      // Scala 3.10.0 detects the illegal cyclic upper bound; this is distinct from Ghelli's growing context.
      val cyclicBoundAccepted: false = typeChecks("""
        object cyclic {
          type Type <: cyclic.Type
        }
      """)
    }

    object Undecidable_SysFSub {

      import scala.compiletime.testing.typeChecks

      type TypeSub[+T] = { type Type <: T }

      // Structural encoding of F<: negation `∀(X <: T). X`.
      type Negate[-T] = DepFn[TypeSub[T]] { def apply(x: TypeSub[T]): x.Type }

      // .. equivalent to
      trait Negate2[-T] {

        type In >: TypeSub[T] <: TypeSub[Any]
        def apply(x: In): x.Type
      }

      trait Negate3[-T] {

        type In >: TypeSub[T] <: TypeSub[Any]
        val x: In
        type Out = x.Type
        def result: Out = ???
      }

      // Unlike `(x: { type Type <: T }) => x.Type`, the structural encoding is contravariant in `T` directly.
      def narrow(value: Negate[Any]): Negate[Boolean] = value

      // Textbook Ghelli-Pierce bound `θ = ∀(X <: Top). ¬(∀(Y <: X). ¬Y)`.
      type ExpandingBound = DepFn[TypeSub[Any]] {
        def apply(x: TypeSub[Any]): Negate[DepFn[TypeSub[x.Type]] { def apply(y: TypeSub[x.Type]): Negate[y.Type] }]
      }

      // In full F<: / DSub, checking `x0.Type <: ∀(X1 <: x0.Type). ¬X1` under `x0.Type <: ExpandingBound`
      // introduces `x1.Type <: x0.Type` and reduces to `x1.Type <: ∀(X2 <: x1.Type). ¬X2`, diverging.
      // Scala 3 instead retains the wider LHS parameter `x: TypeSub[Any]` when comparing dependent `apply` methods.

      // Uncommenting the definition below triggers "Type mismatch" in Scala 3.10.0:
      // def expandingSubtyping(x0: TypeSub[ExpandingBound])(value: x0.Type): DepFn[TypeSub[x0.Type]] {
      //   def apply(x1: TypeSub[x0.Type]): Negate[x1.Type]
      // } = value

      object _Double {

        // Shifting by one outer `Negate` flips LHS and RHS before comparing `apply`, placing `x: TypeSub[x0.Type]`
        // on the LHS so Scala 3 retains the narrowed bound `x.Type <: x0.Type` and diverges (`Recursion limit exceeded.`).
        type DoubleNegate[+S] = Negate[Negate[S]]

        type DivergingBound = Negate[
          DepFn[TypeSub[Nothing]] {
            def apply(u: TypeSub[Nothing]): DoubleNegate[u.Type]
          }
        ]

        // Uncommenting the definition below triggers "Recursion limit exceeded." in Scala 3.10.0:
        // def divergeStructural(x0: TypeSub[DivergingBound])(value: x0.Type): DoubleNegate[x0.Type] = value

        // Direct System F<: formulation using polymorphic function types `[X <: T] => Unit => X`.
        type PolyNegate[-T] = [X <: T] => Unit => X

        def polyNarrow(value: PolyNegate[Any]): PolyNegate[Boolean] = value

        type PolyExpandingBound = [X <: Any] => Unit => PolyNegate[[Y <: X] => Unit => PolyNegate[Y]]

        val polyExpandingSubtypingAccepted: false = typeChecks("""
      def polyExpandingSubtyping[X0 <: PolyExpandingBound](value: X0): [X1 <: X0] => Unit => PolyNegate[X1] = value
      """)

        type PolyDoubleNegate[+S] = PolyNegate[PolyNegate[S]]

        type PolyDivergingBound = PolyNegate[[U <: Nothing] => Unit => PolyDoubleNegate[U]]

        // Uncommenting the definition below triggers "Recursion limit exceeded." in Scala 3.10.0:
        // def divergePoly[X0 <: PolyDivergingBound](value: X0): PolyDoubleNegate[X0] = value
      }

    }
  }

  object InSysDDiamond {

    import TypDemo.InSysDDiamond.*

    def applyAndLeft(f: fnAnd)(a: Boolean): b1 = f(a)

    def applyAndRight(f: fnAnd)(a: TypDemo.idFn): b2 = f(a)

    def applyAndBoth(f: fnAnd)(a: aAnd): b1 & b2 = f(a)

    def applyOrBoth(f: fnOr)(a: aAnd): b1 | b2 = f(a)

    // The common call signatures retain the dependent result through Function1 erasure.
    def applyDepAnd(f: depAnd)(a: mAnd): a.Type & b2 =
      f.asInstanceOf[(x: mAnd) => x.Type & b2](a)

    def applyDepOr(f: depOr)(a: mAnd): a.Type | b2 =
      f.asInstanceOf[(x: mAnd) => x.Type | b2](a)

    val bottomMeet: (Nothing & m1) => Nothing & m1 = x => x

    def avoidCovariant(f: depCov)(make: Boolean => m1): b1 = f(make(vFalse))

    def avoidContravariant(f: depContra)(make: Boolean => m1): Boolean => Boolean = f(make(vFalse))

    def avoidInvariant(f: depInv)(make: Boolean => m1): m1 = f(make(vFalse))

    def avoidInvertedMember(f: depContraInv)(make: Boolean => m1): Nothing => Boolean = f(make(vFalse))

    def avoidCorrelated(f: depSelf)(make: Boolean => m1): Boolean => b1 = f(make(vFalse))

    def avoidIntersected(f: depSelf)(make: Boolean => mAnd): aOr => b1 & b2 = f(make(vFalse))

    def avoidUnion(f: depSelf)(make: Boolean => mOr): aAnd => b1 | b2 = f(make(vFalse))

    // The producer never returns, so the call cannot produce a Boolean.
    def strictBottom(f: TypDemo.idFn)(make: Boolean => Nothing): Nothing =
      f(make(vFalse)).asInstanceOf[Nothing]

    def pureReference(f: depCov)(a: m1): a.Type = f(a)

    def selectAnd(x: mAnd)(value: aOr): b1 & b2 = ((selected: x.Type) => selected)(value)

    def selectOr(x: mOr)(value: aAnd): b1 | b2 = ((selected: x.Type) => selected)(value)

    def composeAnd(x: mAnd)(y: { type Type <: x.Type })(value: y.Type): b1 & b2 = value

    def composeOr(x: mOr)(y: { type Type <: x.Type })(value: y.Type): b1 | b2 = value

    // Inconsistent member bounds define well-formed, uninhabited types.
    val badParam: badMember => badMember = x => x

    val badTypeDef: { type Type = badMember } = new { type Type = badMember }

    val badUnionParam: (badMember | Boolean) => badMember | Boolean = x => x

    val conflictingCall: conflictingFns => Boolean => badMember = f => a => f(a)

    val bottomBadBounds: Nothing => { type Type = badMember } = _ => badTypeDef

    val meetBadBounds: mAnd => { type Type = badMember } = _ => badTypeDef

    // The independent branch still applies when the dependent branch does not match.
    def badMemberNarrowing(x: nestedBoolType)(f: dependentOverload): Boolean =
      f.asInstanceOf[Any => Boolean](vFalse)

    // Under a Nothing parameter, subsumption makes every type a subtype of every function type.
    val bottomIllTypedApp: Nothing => Nothing = _ => vFalse.asInstanceOf[Boolean => Nothing](vTrue)

    // The bounds on x make boolType a subtype of fnType, so y.Type inherits its function bound.
    def vacuousCall(x: badBound)(y: TypDemo.InDSub.boolType)(f: y.Type): Boolean =
      f.asInstanceOf[TypDemo.idFn](vFalse)

    object Malformed {

      // Function1 combines the domains of the intersected functions in Scala.
      lazy val applyAndToUnion: fnAnd => aOr => b1 & b2 = f => a => f(a)

      lazy val applyOrToLeft: fnOr => Boolean => b1 | b2 = f => a => f.asInstanceOf[Boolean => b1 | b2](a)

      lazy val inhabitBadParam: badMember = badParam(InDSub.boolType.asInstanceOf[badMember])

      private val bottomUnboundRefResolves: false =
        scala.compiletime.testing.typeChecks("val bottomUnboundRef: Nothing => Nothing = _ => missing")

      lazy val bottomUnboundRef: Nothing => Nothing = _ => throw new NoSuchElementException("missing")
    }
  }
}
