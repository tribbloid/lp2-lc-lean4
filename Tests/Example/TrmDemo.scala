package Example

import Example.Preamble

/**
  * Shared syntax fixtures for ordinary functions, structural type members, and dependent function types.
  */
object TrmDemo extends Preamble {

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

    object Undecidable {

      /*  TODO: this contains specific example for DSub, DOT et al.
      what about the older undecidability example for System FSub, proposed by Pierce in the article:
        "Bounded quantification is undecidable"? Can this example be:
          - expressed as Scala code?
          - encoded as DSub AST in lean and cause Trm.infer to run out of fuel?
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

      /**
        * WARNING: All the following dependent function types/terms should use structural typing.
        *
        * The reason is explained in this object
        */
      private object __DepFnRemark {

        // Scala DepFn notation are invariant to input types, this is a compromise for backward compatibility.
        type DepId1[T] = (x: T) => x.type

        type DepId2 = [T] =>> ((x: T) => x.type)

        // ... to avoid this, declare it as a structural type instead.
        type ActualDepId1[-T] = { def apply(x: T): x.type }

        trait ActualDepId2[-T] {
          def apply(x: T): x.type
        }
      }

      private type SelfSub[+T] = { type Self >: Nothing <: T }
      private type StepFn[S, Step[_]] = { def apply(v: S): Step[S] }
      private type DivergeFn[L, Step[_]] = { def apply(x0: SelfSub[L]): StepFn[x0.Self, Step] }

      private object __AltForms1 {

        // Top type for objects carrying the single type member `Self`
        type Tag = SelfSub[Any]
        private type Step[S] = { def apply(v: SelfSub[S]): { type Self >: S <: Any } }

        // The Ghelli-Pierce template type in System DSub:
        // Given a tag `u`, returns a structural type whose lower bound is a dependent
        // function from `v` (where v.Self <: u.Self) to a type lower-bounded by `u.Self`.
        type Loop = {
          def apply(u: Tag): { type Self >: Step[u.Self] <: Any }
        }

        // A pure curried identity function `(x0) => (v) => v`.
        // Type checking `v` against the expected return type forces the compiler to decide:
        //   x0.Self <: (x1: { type Self >: Nothing <: x0.Self }) => { type Self >: x0.Self <: Any }
        // In Scala 3, compiling this triggers: "Recursion limit exceeded"
        val divergeLower: DivergeFn[Loop, Step] = new {
          def apply(x0: SelfSub[Loop]): StepFn[x0.Self, Step] = new {
            def apply(v: x0.Self): Step[x0.Self] = v
          }
        }
      }

      private object __AltForms2 {

        type Tag = SelfSub[Any]
        private type Step[S] = {
          def apply(v: SelfSub[S]): { def apply(w: SelfSub[S]): Nothing }
        }

        // Contravariant negation using only dependent function domains and upper bounds:
        type LoopUpper = {
          def apply(u: Tag): { def apply(k: SelfSub[Step[u.Self]]): Nothing }
        }

        // Diverges by alternating between unfolding `x0.Self` and contravariant
        // domain checks on `k` and `w`:
        val divergeUpper: DivergeFn[LoopUpper, Step] = new {
          def apply(x0: SelfSub[LoopUpper]): StepFn[x0.Self, Step] = new {
            def apply(v: x0.Self): Step[x0.Self] = v
          }
        }
      }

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

      // def expandingSubtyping(x0: { type Type <: ExpandingBound })(value: x0.Type): (x1: {
      //   type Type <: x0.Type
      // }) => Negate[x1.Type] = value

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
  }
}
