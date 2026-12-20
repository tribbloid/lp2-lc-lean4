import «Lp2lc».Active.STLC.UId.Infer

namespace Lp2lc.Active.STLC.Root.Trm.Monotone

open Lp2lc.Active.Util

/-- Runtime inference preserves every completed result when fuel increases. -/
theorem termInfer : Conjecture.termInferMonotone := by
  intro refs build trm less more result le h
  induction less generalizing trm more result with
  | zero => simp [infer] at h
  | succ less ih =>
    cases more <;> try omega
    have le := Nat.le_of_succ_le_succ le
    cases trm <;> try cases ‹Pre.AST _ .pure› <;> try cases ‹Pre.AST _ .val›
    all_goals
      simp only [infer.eq_2, infer.eq_3, infer.eq_4, infer.eq_5, infer.eq_6, Rec.Outcome.map] at h ⊢
      repeat split at h
      all_goals simp_all

end Lp2lc.Active.STLC.Root.Trm.Monotone
