import «Lp2lc».Active.STLC.Serial.Proof.Infer

namespace Lp2lc.Active.STLC.AST

open Lp2lc.Active.Util

namespace CertifiedByInfer

/-- A returned value certified at the caller's independently inferred type. -/
abbrev CertifiedVal (typ : Typ) :=
  {value : ExeVal // (value.value.asTrm.infer value.captured).isDecidable (· = typ)}

/-- Certified evaluation preserves runtime corruption and may exhaust its fuel. -/
abbrev Result (typ : Typ) := Rec (Return (CertifiedVal typ))

-- Certification uses the shared monotonicity and inversion lemmas for inference.
/-- Each returned value preserves every successful inference of its source term. -/
private def evalInternal {n} (self : Trm n) (bindings : ExeBindings) :
    Rec (Return {value : ExeVal //
      preservesType (self.infer bindings) (value.value.asTrm.infer value.captured)}) := λ fuel =>
  match fuel, self with
  | 0, _ => .outOfFuel
  | fuel + 1, .pure (.val value) => .yield (.some ⟨.mk n value bindings, λ {inferFuel typ} hInfer => ⟨inferFuel, hInfer⟩⟩)
  | fuel + 1, .pure (.ref _ under) =>
    match hBinding : bindings under.sourceIndex.down with
    | none => .outOfFuel
    | some (.mk context value captured) => .yield (.some ⟨.mk context value captured, by
        rintro (_ | inferFuel) typ hInfer
        · cases hInfer
        · simp only [infer, infer.eq_4, CompilerBindings.get, hBinding, Option.map] at hInfer
          exact ⟨inferFuel, hInfer⟩⟩)
  | fuel + 1, .apply fn arg =>
    letI : DecidableEq (Option Typ) := Option.instDecidableEq (inst := typDecidableLE)
    match evalInternal fn bindings fuel, evalInternal arg bindings fuel with
    | .yield (.some ⟨.mk context (.fn annotation body) captured, fnSafe⟩), .yield (.some argResult) =>
      (infer argResult.val.value.asTrm argResult.val.captured fuel).flatMap (λ checked =>
        if checked = some (resolveType annotation) then
          let bodyBindings := captured.set (context + 1) argResult.val
          have bodyTyped : preservesType (infer (.apply fn arg) bindings)
              (infer (body.apply .only) bodyBindings) := by
            rintro (_ | inferFuel) typ hInfer
            · cases hInfer
            · obtain ⟨input, hFn, hArg⟩ := inferApplySuccess hInfer
              obtain ⟨_ | fnFuel, hFnValue⟩ := fnSafe hFn
              · cases hFnValue
              · obtain ⟨output, hBody, hFnType⟩ := inferFnSuccess hFnValue
                rcases Pre.AST.TFn.inj hFnType with ⟨rfl, rfl⟩
                rcases argResult with ⟨⟨argContext, argValue, argCaptured⟩, argSafe⟩
                have argTyped := argSafe hArg
                exact inferReplace (target := bodyBindings)
                  (by
                    intro index inputTyp hSource
                    simp only [bodyBindings, CompilerBindings.get, NatBindings.get] at hSource ⊢
                    split at hSource <;> simp_all [entryFits, Option.map]) hBody
          (evalInternal (body.apply .only) bodyBindings fuel).map (·.map (λ bodyResult =>
            ⟨bodyResult.val, λ hInfer => (bodyTyped hInfer).elim (λ _ => bodyResult.property)⟩))
        else .outOfFuel)
    | .yield (.some ⟨.mk context (.fnPrimitive tOut op) captured, fnSafe⟩),
        .yield (.some ⟨.mk _ (.lit repr) _, _⟩) =>
      match hCheck : infer (.pure (.val (op repr))) captured fuel with
      | .yield result =>
        if hSame : result = some (resolveType tOut) then
          .yield (.some ⟨.mk context (op repr) captured, by
            rintro (_ | inferFuel) typ hInfer
            · cases hInfer
            · obtain ⟨input, hFn, _⟩ := inferApplySuccess hInfer
              obtain ⟨fnFuel, hFnValue⟩ := fnSafe hFn
              cases fnFuel with
              | zero => cases hFnValue
              | succ fnFuel =>
                simp only [Val.asTrm, infer.eq_6] at hFnValue
                cases hFnValue
                exact ⟨fuel, by rw [hSame] at hCheck; exact hCheck⟩⟩)
        else .yield (.corrupted .malformedFnPrimitive)
      | .outOfFuel => .outOfFuel
    | .yield (.corrupted reason), .yield _
    | .yield _, .yield (.corrupted reason) => .yield (.corrupted reason)
    | _, _ => .outOfFuel

end CertifiedByInfer

/-- Evaluate an independently inferred term and certify its returned value at the inferred type. -/
def eval_certified {n} (self : Trm n) (bindings : ExeBindings := .empty)
    {inferFuel : Nat} {typ : Typ}
    (hInfer : self.infer bindings inferFuel = .yield (some typ)) : CertifiedByInfer.Result typ := λ fuel =>
  (CertifiedByInfer.evalInternal self bindings fuel).map (·.map (λ result =>
    ⟨result.val, (result.property hInfer).imp (λ _ hValue => by rw [hValue])⟩))

end Lp2lc.Active.STLC.AST
