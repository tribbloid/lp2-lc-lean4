import «Lp2lc».Active.STLC.Serial.Infer

namespace Lp2lc.Active.STLC.AST

open Lp2lc.Active.Util

section

variable {n : Nat}

namespace Monotone

/-- Every completed inference result, including rejection, is preserved when fuel increases. -/
theorem termInfer (trm : Trm n)
    (bindings : CompilerBindings) :
    (infer trm bindings).Monotone := by
  intro less more result hFuel hInfer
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

section

variable {fuel : Nat} {typ : Typ} {entries : CompilerBindings}

/-- Recover the matching function and argument types from successful application inference. -/
theorem inferApplySuccess {fn arg : Trm n}
    (hInfer : infer (.apply fn arg) entries (fuel + 1) = .yield (some typ)) :
    ∃ input, infer fn entries fuel = .yield (some (.TFn input typ)) ∧
      infer arg entries fuel = .yield (some input) := by
  simp only [infer.eq_5] at hInfer
  repeat split at hInfer
  all_goals simp_all [LE.le]

/-- Recover the body type and the inferred arrow from successful lambda inference. -/
theorem inferFnSuccess {annotation : Typ n} {body : Binder n .trm}
    (hInfer : infer (.pure (.val (.fn annotation body))) entries (fuel + 1) = .yield (some typ)) :
    let input := resolveType annotation
    ∃ output, infer (body.apply .only)
        (entries.set (n + 1) ⟨n, annotation, .empty⟩) fuel = .yield (some output) ∧
      typ = .TFn input output := by
  cases hBody : infer (body.apply .only)
      (entries.set (n + 1) ⟨n, annotation, .empty⟩) fuel <;>
    (try cases ‹Option Typ›) <;> simp_all [infer.eq_3, Rec.Outcome.map, Option.map]

end

end

end Lp2lc.Active.STLC.AST
