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
      have guardedLaterEquivalence {guardProp : Nat → SiProp}
          (nextEquivalence : ∀ nextTarget nextBound,
            targetStep = nextTarget + 1 → bound = nextBound + 1 → nextTarget ≤ nextBound →
              ((guardProp nextBound).holds nextTarget ↔ (guardProp nextTarget).holds nextTarget)) :
          (atNextStep bound (λ nextStep _ => iprop(▷ (guardProp nextStep)))).holds targetStep ↔
            (atNextStep targetStep (λ nextStep _ => iprop(▷ (guardProp nextStep)))).holds targetStep :=
        match targetStep with
        | 0 =>
          match bound with
          | 0 => Iff.rfl
          | _ + 1 => by
            simp only [atNextStep, SiProp.later_holds_zero]
            exact ⟨λ _ => trivial, λ _ => trivial⟩
        | nextTarget + 1 =>
          match bound with
          | 0 => absurd boundAtLeast (Nat.not_succ_le_zero nextTarget)
          | nextBound + 1 => by
            have stepEquivalence := nextEquivalence nextTarget nextBound rfl rfl
              (Nat.le_of_succ_le_succ boundAtLeast)
            simpa only [atNextStep, SiProp.later_holds_succ] using stepEquivalence
      have compareAtSubStep : ∀ {subSerial} (subTyp : Typ subSerial) (highBound lowBound subStep : Nat)
          (subEnv : ExeBindings) (elemVal : ExeVal),
        subStep < targetStep ∨ (subStep = targetStep ∧ sizeOf subTyp < sizeOf currentTyp) →
          subStep ≤ highBound → subStep ≤ lowBound →
            ((subTyp.isSemanticallySatisfiedUpTo highBound subEnv elemVal).holds subStep ↔
              (subTyp.isSemanticallySatisfiedUpTo lowBound subEnv elemVal).holds subStep) :=
        λ subTyp highBound lowBound subStep subEnv elemVal smallerMeasure highAtLeast lowAtLeast =>
          (stepBoundIrrelevant subTyp subStep highBound subEnv elemVal highAtLeast).trans
            (stepBoundIrrelevant subTyp subStep lowBound subEnv elemVal lowAtLeast).symm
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
      | .TLater innerTyp => by
        simpa only [Typ.isSemanticallySatisfiedUpTo] using
          guardedLaterEquivalence
            (guardProp := λ nextStep => Typ.isSemanticallySatisfiedUpTo innerTyp nextStep currentEnv currentVal)
            (λ nextTarget nextBound targetEq _ nextBounded =>
              have stepStrict : nextTarget < targetStep := targetEq ▸ Nat.lt_succ_self nextTarget
              stepBoundIrrelevant innerTyp nextTarget nextBound currentEnv currentVal nextBounded)
      | .TOnlySelection _ => by
        have selectionBranch : ∀ {memberSerial} (memberTyp : Typ memberSerial) (captured : ExeBindings),
          (atNextStep bound (λ nextStep _ =>
            iprop(▷ (memberTyp.isSemanticallySatisfiedUpTo nextStep captured currentVal)))).holds targetStep ↔
          (atNextStep targetStep (λ nextStep _ =>
            iprop(▷ (memberTyp.isSemanticallySatisfiedUpTo nextStep captured currentVal)))).holds targetStep :=
          λ memberTyp captured =>
            guardedLaterEquivalence
              (guardProp := λ nextStep => memberTyp.isSemanticallySatisfiedUpTo nextStep captured currentVal)
              (λ nextTarget nextBound targetEq _ nextBounded =>
                have stepStrict : nextTarget < targetStep := targetEq ▸ Nat.lt_succ_self nextTarget
                stepBoundIrrelevant memberTyp nextTarget nextBound captured currentVal nextBounded)
        simp only [Typ.isSemanticallySatisfiedUpTo]
        split
        · rename_i memberSerial memberTyp captured _
          exact selectionBranch memberTyp captured
        · exact Iff.rfl
      | .TOnlyMember lowerTyp upperTyp => by
        have memberBranch : ∀ (memberTyp : Typ currentVal.serial),
          (atNextStep bound (λ nextStep _ =>
            let exact := memberTyp.isSemanticallySatisfiedUpTo nextStep currentVal.captured
            iprop(▷ ∀ elemVal,
              (Typ.isSemanticallySatisfiedUpTo lowerTyp nextStep currentEnv elemVal → exact elemVal) ∧
                (exact elemVal → Typ.isSemanticallySatisfiedUpTo upperTyp nextStep currentEnv elemVal)))).holds
              targetStep ↔
          (atNextStep targetStep (λ nextStep _ =>
            let exact := memberTyp.isSemanticallySatisfiedUpTo nextStep currentVal.captured
            iprop(▷ ∀ elemVal,
              (Typ.isSemanticallySatisfiedUpTo lowerTyp nextStep currentEnv elemVal → exact elemVal) ∧
                (exact elemVal → Typ.isSemanticallySatisfiedUpTo upperTyp nextStep currentEnv elemVal)))).holds
              targetStep :=
          λ memberTyp =>
            guardedLaterEquivalence
              (guardProp := λ nextStep =>
                let exact := memberTyp.isSemanticallySatisfiedUpTo nextStep currentVal.captured
                iprop(∀ elemVal,
                  (Typ.isSemanticallySatisfiedUpTo lowerTyp nextStep currentEnv elemVal → exact elemVal) ∧
                    (exact elemVal → Typ.isSemanticallySatisfiedUpTo upperTyp nextStep currentEnv elemVal)))
              (λ nextTarget nextBound targetEq _ nextBounded => by
                have stepStrict : nextTarget < targetStep := targetEq ▸ Nat.lt_succ_self nextTarget
                have atNext {subSerial} (subTyp : Typ subSerial) (subEnv : ExeBindings) (elemVal : ExeVal)
                    {subStep} (subStepBounded : subStep ≤ nextTarget) :=
                  compareAtSubStep subTyp nextBound nextTarget subStep subEnv elemVal
                    (.inl (Nat.lt_of_le_of_lt subStepBounded stepStrict))
                    (Nat.le_trans subStepBounded nextBounded) subStepBounded
                simp only [SiProp.forall_holds, SiProp.and_holds]
                exact forall_congr' (λ elemVal => and_congr
                  (forall_congr' (λ _ => forall_congr' (λ subStepBounded =>
                    imp_congr
                      (atNext lowerTyp currentEnv elemVal subStepBounded)
                      (atNext memberTyp currentVal.captured elemVal subStepBounded))))
                  (forall_congr' (λ _ => forall_congr' (λ subStepBounded =>
                    imp_congr
                      (atNext memberTyp currentVal.captured elemVal subStepBounded)
                      (atNext upperTyp currentEnv elemVal subStepBounded))))))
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
          match targetStep with
          | 0 =>
            match bound with
            | 0 => Iff.rfl
            | _ + 1 => by
              simp only [atNextStep, SiProp.forall_holds]
              refine ⟨λ _ => trivial, λ _ argVal subStep subStepBounded _ callFuel callBudgetBounded => ?_⟩
              have positiveBudget : 1 ≤ 3 ^ callFuel := Nat.one_le_pow callFuel 3 (by decide)
              exact absurd (Nat.le_trans positiveBudget (Nat.le_trans callBudgetBounded subStepBounded))
                (Nat.not_succ_le_zero 0)
          | nextTarget + 1 =>
            match bound with
            | 0 => absurd boundAtLeast (Nat.not_succ_le_zero nextTarget)
            | nextBound + 1 => by
              have nextBounded : nextTarget ≤ nextBound := Nat.le_of_succ_le_succ boundAtLeast
              have inputSmaller : ∀ subStep,
                subStep ≤ nextTarget + 1 →
                  subStep < nextTarget + 1 ∨
                    (subStep = nextTarget + 1 ∧ sizeOf inputTyp < sizeOf (Pre.AST.TFn inputTyp outputTyp)) :=
                λ subStep subStepBounded =>
                  match Nat.lt_or_eq_of_le subStepBounded with
                  | .inl stepStrict => .inl stepStrict
                  | .inr stepEqual => .inr ⟨stepEqual, by decreasing_trivial⟩
              simp only [atNextStep, SiProp.forall_holds]
              refine forall_congr' (λ argVal => forall_congr' (λ subStep => forall_congr' (λ subStepBounded => ?_)))
              refine imp_congr
                (compareAtSubStep inputTyp (nextBound + 1) (nextTarget + 1) subStep currentEnv argVal
                  (inputSmaller subStep subStepBounded)
                  (Nat.le_trans subStepBounded boundAtLeast) subStepBounded)
                (forall_congr' (λ callFuel => forall_congr' (λ callBudgetBounded => ?_)))
              cases currentVal.apply argVal callFuel with
              | outOfFuel => exact Iff.rfl
              | yield outcome =>
                cases outcome with
                | none => exact Iff.rfl
                | some resultValue =>
                  have positiveBudget : 1 ≤ 3 ^ callFuel := Nat.one_le_pow callFuel 3 (by decide)
                  have remainingBounded : subStep - 3 ^ callFuel ≤ nextTarget := by omega
                  exact compareAtSubStep (outputTyp.apply .only) nextBound nextTarget (subStep - 3 ^ callFuel)
                    (currentEnv.set (currentSerial + 1) argVal) resultValue
                    (.inl (Nat.lt_succ_of_le remainingBounded))
                    (Nat.le_trans remainingBounded nextBounded) remainingBounded
        simp only [Typ.isSemanticallySatisfiedUpTo]
        split
        · exact functionBranch
        · exact functionBranch
        · exact Iff.rfl
    termination_by (targetStep, sizeOf currentTyp)
    decreasing_by
      all_goals simp_wf
      all_goals first
        | (rcases smallerMeasure with stepStrict | ⟨rfl, sizeStrict⟩
           · exact Prod.Lex.left _ _ stepStrict
           · exact Prod.Lex.right _ sizeStrict)
        | exact Prod.Lex.left _ _ stepStrict
        | exact Prod.Lex.right _ (by decreasing_trivial)
    (stepBoundIrrelevant typ.value lowStep highStep typ.captured val stepBounded).mp
      ((typ.value.isSemanticallySatisfiedUpTo highStep typ.captured val).closed holdsHigh stepBounded)

end Lp2lc.Active.SysDDiamond
