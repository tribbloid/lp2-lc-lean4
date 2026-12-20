import «Lp2lc».Active.STLC.Serial.Infer

namespace Lp2lc.Active.STLC.AST

open Lp2lc.Active.Util

namespace Monotone

/-- Every completed inference result, including rejection, is preserved when fuel increases. -/
theorem termInfer : Conjecture.termInferMonotone := by
  intro n trm bindings less more result hFuel hInfer
  induction less generalizing n trm bindings more result with
  | zero => simp [infer] at hInfer
  | succ fuel ih =>
    cases more <;> try (exact False.elim (Nat.not_succ_le_zero _ hFuel))
    replace hFuel := Nat.le_of_succ_le_succ hFuel
    cases trm <;> try cases ‹Pure n› <;> try cases ‹Val n›
    all_goals
      simp only [infer.eq_2, infer.eq_3, infer.eq_4, infer.eq_5, infer.eq_6,
        Rec.Outcome.map] at hInfer ⊢
      repeat split at hInfer
      all_goals simp_all

end Monotone

/-- Recover the matching function and argument types from successful application inference. -/
theorem inferApplySuccess : Conjecture.inferApplySuccess := by
  intro n fuel typ entries fn arg hInfer
  simp only [infer.eq_5] at hInfer
  repeat split at hInfer
  all_goals simp_all [LE.le]

/-- Recover the body type and the inferred arrow from successful lambda inference. -/
theorem inferFnSuccess : Conjecture.inferFnSuccess := by
  intro n fuel typ entries annotation body hInfer
  cases hBody : infer (body.apply .only)
      (entries.set (n + 1) ⟨n, annotation, .empty⟩) fuel <;>
    (try cases ‹Option Typ›) <;> simp_all [infer.eq_3, Rec.Outcome.map, Option.map]

/-- Replacing hypothetical entries by inferable runtime values preserves inference. -/
theorem inferReplace : Conjecture.inferReplace := by
  intro n trm source target hReplace fuel typ hInfer
  induction fuel generalizing n trm source target typ with
  | zero => cases hInfer
  | succ fuel ih =>
    cases trm with
    | pure value =>
      cases value with
      | val value =>
        cases value with
        | lit repr => exact ⟨1, by simpa only [infer.eq_2] using hInfer⟩
        | fn annotation body =>
          obtain ⟨output, hBody, rfl⟩ := inferFnSuccess hInfer
          obtain ⟨bodyFuel, hTarget⟩ := ih (target := target.set (n + 1) ⟨n, annotation, .empty⟩)
            (by
              intro index inputTyp
              simp only [CompilerBindings.get, NatBindings.get]
              split <;> first | exact id | exact hReplace index inputTyp) hBody
          exact ⟨bodyFuel + 1, by simp only [infer.eq_3, hTarget, Rec.Outcome.map]; rfl⟩
        | fnPrimitive _ _ => exact ⟨fuel + 1, by simpa only [infer.eq_6] using hInfer⟩
      | ref carrier under =>
        obtain ⟨targetFuel, hTarget⟩ := hReplace under.sourceIndex.down typ
          ⟨fuel, by
            simp only [infer.eq_4] at hInfer
            split at hInfer <;> simp_all⟩
        exact ⟨targetFuel + 1, by
          simp only [infer.eq_4]
          split <;> simp_all [entryFits]⟩
    | apply fn arg =>
      obtain ⟨input, hFn, hArg⟩ := inferApplySuccess hInfer
      obtain ⟨fnFuel, hFnTarget⟩ := ih hReplace hFn
      obtain ⟨argFuel, hArgTarget⟩ := ih hReplace hArg
      exact ⟨max fnFuel argFuel + 1, by
        rw [infer.eq_5,
          Monotone.termInfer fn target fnFuel (max fnFuel argFuel) _ (Nat.le_max_left _ _) hFnTarget,
          Monotone.termInfer arg target argFuel (max fnFuel argFuel) _ (Nat.le_max_right _ _) hArgTarget]
        exact congrArg _ (ite_eq_left (rfl : input = input))⟩

end Lp2lc.Active.STLC.AST
