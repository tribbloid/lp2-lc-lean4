import Iris.BI.SIProp

import «Lp2lc».Active.SysDDiamond.Soundness.Eval

namespace Lp2lc.Active.Util.RecOpt

open Iris Iris.BI

local stepindex Nat

/-- Step-indexed operational safety of a fuel-bounded computation `run` with postcondition `post`.
Each application splits the fuel budget between function, argument, and body, so fuel depth `fuel` consumes
`3 ^ fuel` steps[^dot-iris].

[^dot-iris]: Corresponds to weakest precondition `wp` (`WP e {{ Φ }}`, `theories/pure_program_logic/weakestpre.v`) and
`interp_expr` (`sE⟦ τ ⟧`, `theories/iris_extra/lty.v`) in `Blaisorblade/dot-iris` v1.0. -/
def isSafe (run : RecOpt SysDDiamond.ExeVal) (post : SysDDiamond.ExeVal → SiProp) : SiProp where
  holds step := ∀ fuel : Nat,
    3 ^ fuel ≤ step →
      match run fuel with
      | .outOfFuel => True
      | .yield none => False
      | .yield (some val) => (post val).holds (step - 3 ^ fuel)
  closed holdsHigh stepBounded fuel budgetBounded := by
    have holdsAtHigh := holdsHigh fuel (Nat.le_trans budgetBounded stepBounded)
    revert holdsAtHigh
    cases run fuel with
    | outOfFuel => exact id
    | yield outcome =>
      cases outcome with
      | none => exact id
      | some resultValue =>
        exact λ postHigh => (post resultValue).closed postHigh (Nat.sub_le_sub_right stepBounded (3 ^ fuel))

end Lp2lc.Active.Util.RecOpt

namespace Lp2lc.Active.SysDDiamond

open Iris Iris.BI

local stepindex Nat

/-- Guards a step-indexed proposition at `step` by returning `True` at step zero and invoking `body` at `nextStep < step`
to support well-founded recursion over the step index. -/
private def atNextStep (step : Nat) (body : (nextStep : Nat) → nextStep < step → SiProp) : SiProp :=
  match step with
  | 0 => iprop(True)
  | nextStep + 1 => body nextStep (Nat.lt_succ_self nextStep)

namespace Pre

mutual

/-- Compare syntax under a correspondence between reference slots. Opening binders at their serial
proxies exposes all references, including those in annotations and every primitive result. -/
private def AST.sameSyntax {params serial label} (left : AST params label) (right : SysDDiamond.AST serial label)
    (get : ∀ index, params.I.getTRef index) (encode : (repr : params.B) → String)
    (related : (source : params.I.Index) → (target : Nat) → Prop) : Prop :=
  match left, right with
  | .TTop, .TTop
  | .TBot, .TBot
  | .TLit, .TLit => True
  | .lit first, .lit second => encode first = second
  | .ref _ first, .ref _ second => related first.sourceIndex second.sourceIndex.down
  | .TAnd left₁ left₂, .TAnd right₁ right₂
  | .TOr left₁ left₂, .TOr right₁ right₂
  | .TOnlyMember left₁ left₂, .TOnlyMember right₁ right₂
  | .apply left₁ left₂, .apply right₁ right₂ =>
    left₁.sameSyntax right₁ get encode related ∧ left₂.sameSyntax right₂ get encode related
  | .TOnlySelection first, .TOnlySelection second
  | .TSingleton first, .TSingleton second
  | .onlyTypeDef first, .onlyTypeDef second
  | .val first, .val second
  | .pure first, .pure second
  | .TLater first, .TLater second
  | .skip first, .skip second => first.sameSyntax second get encode related
  | .TFn input₁ output₁, .TFn input₂ output₂ =>
    input₁.sameSyntax input₂ get encode related ∧ output₁.sameSyntax output₂ get encode related
  | .fn input₁ output₁ body₁, .fn input₂ output₂ body₂ =>
    input₁.sameSyntax input₂ get encode related ∧ output₁.sameSyntax output₂ get encode related ∧
    body₁.sameSyntax body₂ get encode related
  | .fnPrimitive output₁ operation₁, .fnPrimitive output₂ operation₂ =>
    output₁.sameSyntax output₂ get encode related ∧ ∀ repr,
      (operation₁ repr).sameSyntax (operation₂ (encode repr)) get encode related
  | _, _ => False

/-- Compare both bodies at the next binder, keeping the original correspondence for free references. -/
private def Binded.sameSyntax {params serial label} (left : Binded params label)
    (right : SysDDiamond.Binded serial label) (get : ∀ index, params.I.getTRef index)
    (encode : (repr : params.B) → String) (related : (source : params.I.Index) → (target : Nat) → Prop) : Prop :=
  match left with
  | .mk body => (body (get params.Next.index)).sameSyntax (right.apply .only) get encode related

end

end Pre

/-- Singleton identity compares local binders by their position inside the value and free references
by their captured values. Folding the closure builds a comparison for each slot, but only referenced
slots constrain equality. Unresolved references inside open syntax retain their slot number. -/
def ExeVal.sameValue (left right : ExeVal) : Prop :=
  left.recOn (motive_1 := λ _ => ExeVal → Prop) (motive_2 := λ _ => Util.NatBindings (ExeVal → Prop))
    (λ serial value _ captured other =>
      value.sameSyntax other.value (λ _ => .only) id (λ source target =>
        match source.down - serial, target - other.serial with
        | 0, 0 =>
          match captured source.down, other.captured target with
          | some compare, some found => compare found
          | none, none => source.down = target
          | _, _ => False
        | first, second => first = second))
    .empty (λ _ index _ previous compare => previous.set index compare) right

namespace Typ

/-- Interprets a type `typ` as a step-indexed value predicate up to step index `step`. Stored types and function bodies
restart at strictly smaller indices in the environment captured by their definition. -/
private def isSemanticallySatisfiedUpTo {serial} (typ : Typ serial) (step : Nat) (env : ExeBindings)
    (val : ExeVal) : SiProp :=
  match typ with
  | .TTop => iprop(True)
  | .TBot => iprop(False)
  | .TAnd left right =>
    iprop(isSemanticallySatisfiedUpTo left step env val ∧ isSemanticallySatisfiedUpTo right step env val)
  | .TOr left right =>
    iprop(isSemanticallySatisfiedUpTo left step env val ∨ isSemanticallySatisfiedUpTo right step env val)
  | .TLit =>
    match val.value with
    | .lit _ => iprop(True)
    | _ => iprop(False)
  | .TFn input output =>
    match val.value with
    | .fn _ _ _
    | .fnPrimitive _ _ =>
      atNextStep step (λ nextStep _ => iprop(∀ argVal,
        isSemanticallySatisfiedUpTo input step env argVal →
          (val.apply argVal).isSafe
            (isSemanticallySatisfiedUpTo (output.apply .only) nextStep (env.set (serial + 1) argVal))))
    | _ => iprop(False)
  | .TOnlyMember lower upper =>
    match val.value with
    | .onlyTypeDef memberTyp =>
      atNextStep step (λ nextStep _ =>
        let exact := isSemanticallySatisfiedUpTo memberTyp nextStep val.captured
        iprop(▷ ∀ elemVal,
          (isSemanticallySatisfiedUpTo lower nextStep env elemVal → exact elemVal) ∧
            (exact elemVal → isSemanticallySatisfiedUpTo upper nextStep env elemVal)))
    | _ => iprop(False)
  | .TOnlySelection path =>
    match Pure.evaluate path env with
    | some ⟨_, .onlyTypeDef memberTyp, captured⟩ =>
      atNextStep step (λ nextStep _ => iprop(▷ (isSemanticallySatisfiedUpTo memberTyp nextStep captured val)))
    | _ => iprop(False)
  | .TSingleton path =>
    match Pure.evaluate path env with
    | some expected => iprop(⌜expected.sameValue val⌝)
    | none => iprop(False)
  | .TLater inner => atNextStep step (λ nextStep _ => iprop(▷ (isSemanticallySatisfiedUpTo inner nextStep env val)))

end Typ

/-- Step-indexed membership of `val` in `typ`. Free paths in the expected type resolve in its own captured
bindings, independently of the bindings captured by `val`[^dot-iris].

[^dot-iris]: Corresponds to `pty_interp` (`V⟦ T ⟧`) in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/lr/dot_lty.v`,
`theories/Dot/lr/unary_lr.v`). -/
def ExeTyp.isSemanticallySatisfiedBy {serial} (typ : ExeTyp serial) (val : ExeVal) : SiProp where
  holds step := (typ.value.isSemanticallySatisfiedUpTo step typ.captured val).holds step
  closed {highStep lowStep} holdsHigh stepBounded :=
    let rec stepBoundIrrelevant {currentSerial} (currentTyp : Typ currentSerial) (targetStep bound : Nat)
        (currentEnv : ExeBindings) (currentVal : ExeVal) (boundAtLeast : targetStep ≤ bound) :
        (currentTyp.isSemanticallySatisfiedUpTo bound currentEnv currentVal).holds targetStep ↔
          (currentTyp.isSemanticallySatisfiedUpTo targetStep currentEnv currentVal).holds targetStep :=
      match currentTyp with
      | .TTop => by simp only [Typ.isSemanticallySatisfiedUpTo]
      | .TBot => by simp only [Typ.isSemanticallySatisfiedUpTo]
      | .TAnd leftTyp rightTyp => by
        simp only [Typ.isSemanticallySatisfiedUpTo, SiProp.and_holds]
        exact and_congr
          (stepBoundIrrelevant leftTyp targetStep bound currentEnv currentVal boundAtLeast)
          (stepBoundIrrelevant rightTyp targetStep bound currentEnv currentVal boundAtLeast)
      | .TOr leftTyp rightTyp => by
        simp only [Typ.isSemanticallySatisfiedUpTo, SiProp.or_holds]
        exact or_congr
          (stepBoundIrrelevant leftTyp targetStep bound currentEnv currentVal boundAtLeast)
          (stepBoundIrrelevant rightTyp targetStep bound currentEnv currentVal boundAtLeast)
      | .TLit => by simp only [Typ.isSemanticallySatisfiedUpTo]
      | .TSingleton _ => by simp only [Typ.isSemanticallySatisfiedUpTo]
      | .TLater innerTyp =>
        match targetStep, bound with
        | 0, 0 => Iff.rfl
        | 0, _ + 1 => by
          simp only [Typ.isSemanticallySatisfiedUpTo, atNextStep, SiProp.later_holds_zero]
          exact ⟨λ _ => trivial, λ _ => trivial⟩
        | targetPred + 1, 0 => absurd boundAtLeast (Nat.not_succ_le_zero targetPred)
        | targetPred + 1, boundPred + 1 => by
          have innerEquivalence := stepBoundIrrelevant innerTyp targetPred boundPred currentEnv currentVal
            (Nat.le_of_succ_le_succ boundAtLeast)
          simpa only [Typ.isSemanticallySatisfiedUpTo, atNextStep, SiProp.later_holds_succ] using innerEquivalence
      | .TOnlySelection _ => by
        have selectionBranch : ∀ {memberSerial} (memberTyp : Typ memberSerial) (captured : ExeBindings),
          (atNextStep bound (λ nextStep _ =>
            iprop(▷ (Typ.isSemanticallySatisfiedUpTo memberTyp nextStep captured currentVal)))).holds targetStep ↔
          (atNextStep targetStep (λ nextStep _ =>
            iprop(▷ (Typ.isSemanticallySatisfiedUpTo memberTyp nextStep captured currentVal)))).holds targetStep :=
          λ memberTyp captured =>
            match targetStep, bound with
            | 0, 0 => Iff.rfl
            | 0, _ + 1 => by
              simp only [atNextStep, SiProp.later_holds_zero]
              exact ⟨λ _ => trivial, λ _ => trivial⟩
            | targetPred + 1, 0 => absurd boundAtLeast (Nat.not_succ_le_zero targetPred)
            | targetPred + 1, boundPred + 1 => by
              have memberEquivalence := stepBoundIrrelevant memberTyp targetPred boundPred captured currentVal
                (Nat.le_of_succ_le_succ boundAtLeast)
              simpa only [atNextStep, SiProp.later_holds_succ] using memberEquivalence
        simp only [Typ.isSemanticallySatisfiedUpTo]
        split
        · rename_i memberSerial memberTyp captured _
          exact selectionBranch memberTyp captured
        · exact Iff.rfl
      | .TOnlyMember lowerTyp upperTyp => by
        have memberBranch : ∀ (memberTyp : Typ currentVal.serial),
          (atNextStep bound (λ nextStep _ =>
            let exact := Typ.isSemanticallySatisfiedUpTo memberTyp nextStep currentVal.captured
            iprop(▷ ∀ elemVal,
              (Typ.isSemanticallySatisfiedUpTo lowerTyp nextStep currentEnv elemVal → exact elemVal) ∧
                (exact elemVal → Typ.isSemanticallySatisfiedUpTo upperTyp nextStep currentEnv elemVal)))).holds
              targetStep ↔
          (atNextStep targetStep (λ nextStep _ =>
            let exact := Typ.isSemanticallySatisfiedUpTo memberTyp nextStep currentVal.captured
            iprop(▷ ∀ elemVal,
              (Typ.isSemanticallySatisfiedUpTo lowerTyp nextStep currentEnv elemVal → exact elemVal) ∧
                (exact elemVal → Typ.isSemanticallySatisfiedUpTo upperTyp nextStep currentEnv elemVal)))).holds
              targetStep :=
          λ memberTyp =>
            match targetStep, bound with
            | 0, 0 => Iff.rfl
            | 0, _ + 1 => by
              simp only [atNextStep, SiProp.later_holds_zero]
              exact ⟨λ _ => trivial, λ _ => trivial⟩
            | targetPred + 1, 0 => absurd boundAtLeast (Nat.not_succ_le_zero targetPred)
            | targetPred + 1, boundPred + 1 => by
              have predecessorBounded : targetPred ≤ boundPred := Nat.le_of_succ_le_succ boundAtLeast
              have lowerEquivalence : ∀ elemVal subStep,
                subStep ≤ targetPred →
                  ((Typ.isSemanticallySatisfiedUpTo lowerTyp boundPred currentEnv elemVal).holds subStep ↔
                    (Typ.isSemanticallySatisfiedUpTo lowerTyp targetPred currentEnv elemVal).holds subStep) :=
                λ elemVal subStep subStepBounded =>
                  (stepBoundIrrelevant lowerTyp subStep boundPred currentEnv elemVal
                    (Nat.le_trans subStepBounded predecessorBounded)).trans
                    (stepBoundIrrelevant lowerTyp subStep targetPred currentEnv elemVal subStepBounded).symm
              have memberEquivalence : ∀ elemVal subStep,
                subStep ≤ targetPred →
                  ((Typ.isSemanticallySatisfiedUpTo memberTyp boundPred currentVal.captured elemVal).holds subStep ↔
                    (Typ.isSemanticallySatisfiedUpTo memberTyp targetPred currentVal.captured elemVal).holds subStep) :=
                λ elemVal subStep subStepBounded =>
                  (stepBoundIrrelevant memberTyp subStep boundPred currentVal.captured elemVal
                    (Nat.le_trans subStepBounded predecessorBounded)).trans
                    (stepBoundIrrelevant memberTyp subStep targetPred currentVal.captured elemVal subStepBounded).symm
              have upperEquivalence : ∀ elemVal subStep,
                subStep ≤ targetPred →
                  ((Typ.isSemanticallySatisfiedUpTo upperTyp boundPred currentEnv elemVal).holds subStep ↔
                    (Typ.isSemanticallySatisfiedUpTo upperTyp targetPred currentEnv elemVal).holds subStep) :=
                λ elemVal subStep subStepBounded =>
                  (stepBoundIrrelevant upperTyp subStep boundPred currentEnv elemVal
                    (Nat.le_trans subStepBounded predecessorBounded)).trans
                    (stepBoundIrrelevant upperTyp subStep targetPred currentEnv elemVal subStepBounded).symm
              simp only [atNextStep, SiProp.later_holds_succ, SiProp.forall_holds, SiProp.and_holds]
              exact forall_congr' (λ elemVal => and_congr
                (forall_congr' (λ subStep => forall_congr' (λ subStepBounded =>
                  imp_congr (lowerEquivalence elemVal subStep subStepBounded)
                    (memberEquivalence elemVal subStep subStepBounded))))
                (forall_congr' (λ subStep => forall_congr' (λ subStepBounded =>
                  imp_congr (memberEquivalence elemVal subStep subStepBounded)
                    (upperEquivalence elemVal subStep subStepBounded)))))
        simp only [Typ.isSemanticallySatisfiedUpTo]
        split
        · rename_i memberTyp _
          exact memberBranch memberTyp
        · exact Iff.rfl
      | .TFn inputTyp outputTyp => by
        have functionBranch :
            (atNextStep bound (λ nextStep _ => iprop(∀ argVal,
              Typ.isSemanticallySatisfiedUpTo inputTyp bound currentEnv argVal →
                (currentVal.apply argVal).isSafe
                  (Typ.isSemanticallySatisfiedUpTo (outputTyp.apply .only) nextStep
                    (currentEnv.set (currentSerial + 1) argVal))))).holds targetStep ↔
            (atNextStep targetStep (λ nextStep _ => iprop(∀ argVal,
              Typ.isSemanticallySatisfiedUpTo inputTyp targetStep currentEnv argVal →
                (currentVal.apply argVal).isSafe
                  (Typ.isSemanticallySatisfiedUpTo (outputTyp.apply .only) nextStep
                    (currentEnv.set (currentSerial + 1) argVal))))).holds targetStep :=
          match targetStep, bound with
          | 0, 0 => Iff.rfl
          | 0, _ + 1 => by
            simp only [atNextStep, SiProp.forall_holds]
            refine ⟨λ _ => trivial, λ _ argVal subStep subStepBounded _ callFuel callBudgetBounded => ?_⟩
            have positiveBudget : 1 ≤ 3 ^ callFuel := Nat.one_le_pow callFuel 3 (by decide)
            exact absurd (Nat.le_trans positiveBudget (Nat.le_trans callBudgetBounded subStepBounded))
              (Nat.not_succ_le_zero 0)
          | targetPred + 1, 0 => absurd boundAtLeast (Nat.not_succ_le_zero targetPred)
          | targetPred + 1, boundPred + 1 => by
            have predecessorBounded : targetPred ≤ boundPred := Nat.le_of_succ_le_succ boundAtLeast
            have inputEquivalence : ∀ argVal subStep,
              subStep ≤ targetPred + 1 →
                ((Typ.isSemanticallySatisfiedUpTo inputTyp (boundPred + 1) currentEnv argVal).holds subStep ↔
                  (Typ.isSemanticallySatisfiedUpTo inputTyp (targetPred + 1) currentEnv argVal).holds subStep) :=
              λ argVal subStep subStepBounded =>
                (stepBoundIrrelevant inputTyp subStep (boundPred + 1) currentEnv argVal
                  (Nat.le_trans subStepBounded boundAtLeast)).trans
                  (stepBoundIrrelevant inputTyp subStep (targetPred + 1) currentEnv argVal subStepBounded).symm
            have outputEquivalence : ∀ argVal subStep,
              subStep ≤ targetPred + 1 →
                ∀ callFuel,
                  3 ^ callFuel ≤ subStep →
                    ∀ resultValue,
                      (Typ.isSemanticallySatisfiedUpTo (outputTyp.apply .only) boundPred
                        (currentEnv.set (currentSerial + 1) argVal) resultValue).holds (subStep - 3 ^ callFuel) ↔
                      (Typ.isSemanticallySatisfiedUpTo (outputTyp.apply .only) targetPred
                        (currentEnv.set (currentSerial + 1) argVal) resultValue).holds (subStep - 3 ^ callFuel) :=
              λ argVal subStep subStepBounded callFuel callBudgetBounded resultValue =>
                have positiveBudget : 1 ≤ 3 ^ callFuel := Nat.one_le_pow callFuel 3 (by decide)
                have remainingBounded : subStep - 3 ^ callFuel ≤ targetPred := by omega
                (stepBoundIrrelevant (outputTyp.apply .only) (subStep - 3 ^ callFuel) boundPred
                  (currentEnv.set (currentSerial + 1) argVal) resultValue
                  (Nat.le_trans remainingBounded predecessorBounded)).trans
                  (stepBoundIrrelevant (outputTyp.apply .only) (subStep - 3 ^ callFuel) targetPred
                    (currentEnv.set (currentSerial + 1) argVal) resultValue remainingBounded).symm
            simp only [atNextStep, SiProp.forall_holds]
            refine forall_congr' (λ argVal => forall_congr' (λ subStep => forall_congr' (λ subStepBounded => ?_)))
            refine imp_congr (inputEquivalence argVal subStep subStepBounded)
              (forall_congr' (λ callFuel => forall_congr' (λ callBudgetBounded => ?_)))
            cases currentVal.apply argVal callFuel with
            | outOfFuel => exact Iff.rfl
            | yield outcome =>
              cases outcome with
              | none => exact Iff.rfl
              | some resultValue =>
                exact outputEquivalence argVal subStep subStepBounded callFuel callBudgetBounded resultValue
        simp only [Typ.isSemanticallySatisfiedUpTo]
        split
        · exact functionBranch
        · exact functionBranch
        · exact Iff.rfl
    termination_by (targetStep, sizeOf currentTyp)
    decreasing_by
      all_goals simp_wf
      all_goals first
        | exact Prod.Lex.left _ _ (by omega)
        | (rcases Nat.lt_or_eq_of_le subStepBounded with subStepStrict | rfl
           · exact Prod.Lex.left _ _ subStepStrict
           · exact Prod.Lex.right _ (by decreasing_trivial))
        | exact Prod.Lex.right _ (by decreasing_trivial)
    (stepBoundIrrelevant typ.value lowStep highStep typ.captured val stepBounded).mp
      ((typ.value.isSemanticallySatisfiedUpTo highStep typ.captured val).closed holdsHigh stepBounded)

end Lp2lc.Active.SysDDiamond
