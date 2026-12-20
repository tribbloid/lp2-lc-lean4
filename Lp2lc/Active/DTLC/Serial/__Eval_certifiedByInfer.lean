import «Lp2lc».Active.DTLC.Serial.Proof.Infer

namespace Lp2lc.Active.DTLC.AST

open Lp2lc.Active.Util

namespace CertifiedByInfer

/-- A returned value certified at the caller's independently inferred type. -/
abbrev CertifiedVal (typ : Typ) :=
  {value : ExeVal // (value.value.asTrm.infer value.captured).isDecidable (· = typ)}

/-- Corruption is an allowed runtime exit; evaluation may also exhaust its fuel. -/
abbrev Result (typ : Typ) := Rec (Return (CertifiedVal typ))

private def evalInternal {n} (self : Trm n) (bindings : ExeBindings) : Rec (Return ExeVal) := λ fuel =>
  -- TODO: this may be useless and needs to be removed, "eval_certified should build certified result in every step".
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    match self with
    | .pure (.val value) => .yield (.some ⟨n, value, bindings⟩)
    | .pure (.ref _ under) =>
      match bindings under.sourceIndex.down with
      | some value => .yield (.some value)
      | none => .outOfFuel
    | .apply fn arg =>
      match evalInternal fn bindings fuel, evalInternal arg bindings fuel with
      | .yield (.some ⟨context, .fn input body, captured⟩), .yield (.some argument) =>
        (hasType argument input fuel).flatMap (λ accepted =>
          if accepted then evalInternal (body.apply .only) (captured.set (context + 1) argument) fuel
          else .outOfFuel)
      | .yield (.some ⟨context, .fnPrimitive output op, captured⟩),
          .yield (.some ⟨_, .lit repr, _⟩) =>
        let value : ExeVal := ⟨context, op repr, captured⟩
        (hasType value (output.apply .only) fuel).map (λ accepted =>
          if accepted then .some value else .corrupted .malformedFnPrimitive)
      | .yield (.corrupted reason), .yield _
      | .yield _, .yield (.corrupted reason) => .yield (.corrupted reason)
      | _, _ => .outOfFuel

end CertifiedByInfer

/-- Evaluate an independently inferred term and certify its returned value at the inferred type. -/
def eval_certified {n} (self : Trm n) (bindings : ExeBindings := .empty)
    {inferFuel : Nat} {typ : Typ}
    (_hInfer : self.infer bindings inferFuel = .yield (some typ)) : CertifiedByInfer.Result typ := λ fuel =>
  -- Every returned closure preserves each successful source inference, including under parameter replacement.
  have evalPreserves : ∀ {m} {evalFuel} {trm : Trm m} {env} {val},
      CertifiedByInfer.evalInternal trm env evalFuel = .yield (.some val) →
        preservesType (trm.infer env) (val.value.asTrm.infer val.captured) := by
    intro m evalFuel trm env val hEval srcFuel srcTyp hInfer
    induction evalFuel generalizing m trm env val srcFuel srcTyp with
    | zero => cases hEval
    | succ restEval ih =>
      cases srcFuel with
      | zero => cases hInfer
      | succ restInfer =>
        cases trm with
        | pure source =>
          cases source with
          | val valSource =>
            cases hEval
            exact ⟨restInfer + 1, hInfer⟩
          | ref carrier under =>
            simp only [CertifiedByInfer.evalInternal] at hEval
            split at hEval
            · rename_i result hBinding
              cases hEval
              rcases val with ⟨context, valSource, captured⟩
              exact ⟨restInfer, by
                simpa only [infer.eq_5, CompilerBindings.get, CompilerBindings.breakpoint,
                  NatBindings.get, hBinding, Option.map, Option.orElse] using hInfer⟩
            · cases hEval
        | apply fn arg =>
          obtain ⟨input, output, hFn, _hArg, rfl⟩ := inferApplySuccess hInfer
          simp only [CertifiedByInfer.evalInternal, Rec.Outcome.flatMap, Rec.Outcome.map] at hEval
          split at hEval
          all_goals (repeat split at hEval)
          all_goals try cases hEval
          all_goals subst_vars
          all_goals obtain ⟨_ | fnFuel, hFnValue⟩ := ih (trm := fn) (by assumption) hFn
          all_goals try cases hFnValue
          · rename_i context annotation body captured argument hFnEval hArgEval checkResult hCheck
            obtain ⟨bodyTyp, hBody, hFnType⟩ := inferFnSuccess hFnValue
            cases hFnType
            obtain ⟨bodyFuel, hBodyTyped⟩ := inferReplace
              (target := CompilerBindings.breakpoint (captured.set (context + 1) argument))
              (by
                intro index inputTyp hSource
                simp only [CompilerBindings.get, NatBindings.get] at hSource ⊢
                rcases argument with ⟨argContext, argValue, argCaptured⟩
                split at hSource <;> simp_all [entryFits, Option.map]
                exact ⟨restEval, by
                  simpa only [hSource] using hasTypeSound hCheck⟩) hBody
            simp only [Pre.Binder.apply, Pre.Binder.mk]
            rw [resolveTypeResolve, inferNormalized hBody]
            exact ih hEval hBodyTyped
          · rename_i context expected op captured argContext repr argCaptured hFnEval hArgEval checkResult hCheck
            exact ⟨restEval, by
              have hSound := hasTypeSound hCheck
              simp only [Pre.Binder.apply, Pre.Binder.mk]
              rw [resolveTypeResolve]
              exact hSound⟩
  match hEval : CertifiedByInfer.evalInternal self bindings fuel with
  | .yield (.some value) => .yield (.some ⟨value, by
      obtain ⟨valueFuel, hValue⟩ := evalPreserves hEval _hInfer
      exact ⟨valueFuel, by rw [hValue]⟩⟩)
  | .yield (.corrupted reason) => .yield (.corrupted reason)
  | .outOfFuel => .outOfFuel

end Lp2lc.Active.DTLC.AST
