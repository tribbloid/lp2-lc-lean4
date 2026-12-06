import Batteries.Tactic.OpenPrivate

import «Lp2lc».Active.DSub.Serial.Infer

namespace Lp2lc.Active.DSub.AST

open Lp2lc.Active.Util

open private resolveType from Lp2lc.Active.DSub.Serial.Infer

namespace CertifiedByInfer

/-- A returned value whose independently inferred type passes the existing subtype check. -/
abbrev CertifiedVal (typ : CompilerTyp) :=
  {value : ExeVal // (value.value.asTrm.infer value.captured).isDecidable
    (λ actual => ∃ fuel, actual.subtype typ .empty fuel = .yield true)}

/-- Certified evaluation preserves runtime corruption and may exhaust its fuel. -/
abbrev Result (typ : CompilerTyp) := Rec (Return (CertifiedVal typ))

-- Keep rejection separate from fuel exhaustion so primitives can report a broken result contract.
/-- Validate a closure by re-inferring it in its own captures and checking its inferred subtype. -/
private def certify (value : ExeVal) (expected : CompilerTyp) : RecOpt (CertifiedVal expected) := λ fuel =>
  match hValue : value.value.asTrm.infer (CompilerBindings.breakpoint value.captured) fuel with
  | .yield (some actual) =>
    match hSubtype : actual.subtype expected .empty fuel with
    | .yield true => .yield (some ⟨value, ⟨fuel, by
        rw [hValue]
        exact ⟨fuel, hSubtype⟩⟩⟩)
    | .yield false => .yield none
    | .outOfFuel => .outOfFuel
  | .yield none => .yield none
  | .outOfFuel => .outOfFuel

/-- A successful certificate retains the closure supplied by evaluation. -/
private theorem certifyValue {value : ExeVal} {expected : CompilerTyp} {fuel : Nat}
    {result : CertifiedVal expected} (h : certify value expected fuel = .yield (some result)) :
    result.val = value := by
  simp only [certify] at h
  repeat split at h
  all_goals cases h
  rfl

/-- Call-by-value evaluation with lexical captures and a checked primitive result contract. -/
private def evalInternal {n} (self : Trm n) (bindings : ExeBindings) (validationFuel : Nat) :
    Rec (Return ExeVal) := λ fuel =>
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    match self with
    | .pure (.val value) => .yield (.some ⟨n, value, bindings⟩)
    | .pure (.ref _ under) =>
      match bindings under.sourceIndex.down with
      | some value => .yield (.some value)
      | none => sorry
    | .apply fn arg =>
      match evalInternal fn bindings validationFuel fuel, evalInternal arg bindings validationFuel fuel with
      | .yield (.some ⟨context, .fn _ body, captured⟩), .yield (.some argument) =>
        evalInternal (body.apply .only) (captured.set (context + 1) argument) validationFuel fuel
      | .yield (.some ⟨context, .fnPrimitive output op, captured⟩),
          .yield (.some (argument@⟨_, .lit repr, _⟩)) =>
        let applied := CompilerBindings.breakpoint (captured.set (context + 1) argument)
        (resolveType (output.apply .only) applied validationFuel).flatMap (λ
          | some expected =>
            (certify ⟨context, op repr, captured⟩ ⟨context + 1, expected, .empty⟩ validationFuel).map (λ
              | some result => .some result.val
              | none => .corrupted .malformedFnPrimitive)
          | none => sorry)
      | .yield (.corrupted reason), .yield _
      | .yield _, .yield (.corrupted reason) => .yield (.corrupted reason)
      | .yield (.some _), .yield (.some _) => sorry
      | .outOfFuel, _
      | _, .outOfFuel => .outOfFuel

end CertifiedByInfer

/-- Evaluate an independently inferred term and certify its returned value at the inferred type. -/
def eval_certified {n} (self : Trm n) (bindings : ExeBindings := .empty)
    {inferFuel : Nat} {typ : CompilerTyp}
    (hInfer : self.infer bindings inferFuel = .yield (some typ)) : CertifiedByInfer.Result typ := λ fuel =>
  let _ := hInfer
  let validationFuel := max inferFuel fuel
  (CertifiedByInfer.evalInternal self bindings validationFuel fuel).flatMap (λ
    | .corrupted reason => .yield (.corrupted reason)
    | .some value =>
      (CertifiedByInfer.certify value typ validationFuel).flatMap (λ
        | some certified => .yield (.some certified)
        | none => sorry))

/-- Erasing a certified value gives the same closure as call-by-value evaluation. -/
private theorem evalCertifiedValue {n} {self : Trm n} {bindings : ExeBindings} {inferFuel fuel : Nat}
    {typ : CompilerTyp} (hInfer : self.infer bindings inferFuel = .yield (some typ))
    {result : CertifiedByInfer.CertifiedVal typ}
    (hEval : self.eval_certified bindings hInfer fuel = .yield (.some result)) :
    CertifiedByInfer.evalInternal self bindings (max inferFuel fuel) fuel = .yield (.some result.val) := by
  cases hRun : CertifiedByInfer.evalInternal self bindings (max inferFuel fuel) fuel <;>
    (try cases ‹Return ExeVal›) <;> simp [eval_certified, hRun, Rec.Outcome.flatMap] at hEval
  split at hEval
  · rename_i certified hCheck
    cases certified with
    | some certified =>
      cases hEval
      rw [CertifiedByInfer.certifyValue hCheck]
    | none => sorry
  · cases hEval

end Lp2lc.Active.DSub.AST
