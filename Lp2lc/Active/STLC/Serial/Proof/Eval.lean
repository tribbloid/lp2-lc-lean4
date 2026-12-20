import «Lp2lc».Active.STLC.Serial.Eval
import «Lp2lc».Active.STLC.Serial.Proof.Infer

namespace Lp2lc.Active.STLC.AST

open Lp2lc.Active.Util

namespace Monotone

/-- Evaluation that succeeds with smaller fuel succeeds with the same value at larger fuel. -/
theorem termEval : Conjecture.termEvalMonotone := by
  intro n trm bindings less more result hFuel hEval
  induction less generalizing n trm bindings more result with
  | zero => simp [eval] at hEval
  | succ fuel ih =>
    cases more <;> try (exact False.elim (Nat.not_succ_le_zero _ hFuel))
    replace hFuel := Nat.le_of_succ_le_succ hFuel
    cases trm <;> (try cases ‹Pure n›) <;> simp only [eval.eq_2, eval.eq_3, eval.eq_4] at hEval ⊢
    all_goals
      repeat split at hEval
      all_goals simp_all
      all_goals
        first
        | rename_i context tIn body captured value hFn hArg
          cases hCheck : infer value.value.asTrm value.captured fuel with
          | outOfFuel => simp [hCheck, Rec.Outcome.flatMap] at hEval
          | yield typ =>
            have hMore := termInfer _ _ _ _ _ hFuel hCheck
            simp only [hCheck, hMore, Rec.Outcome.flatMap] at hEval ⊢
            split at hEval <;> simp_all
        | rename_i context tOut op captured argContext repr argCaptured hFn hArg
          cases hCheck : infer (.pure (.val (op repr))) captured fuel with
          | outOfFuel => simp [hCheck, Rec.Outcome.map] at hEval
          | yield typ =>
            have hMore := termInfer _ _ _ _ _ hFuel hCheck
            simpa only [hCheck, hMore] using hEval
        | subst_vars; cases ‹Return ExeVal› <;>
            (try cases ‹ExeVal›) <;> (try cases ‹Val _›) <;> first | rfl | grind

end Monotone

namespace Fundamental

/-- Successful inference excludes evaluation rejection and preserves the inferred type of every result. -/
theorem inferEvalSafety : Conjecture.inferEvalSafety := by
  intro n trm bindings inferFuel typ hInfer evalFuel
  induction evalFuel generalizing n trm bindings inferFuel typ with
  | zero => trivial
  | succ evalFuel ih =>
    cases inferFuel with
    | zero => simp [infer] at hInfer
    | succ inferFuel =>
      cases trm with
      | pure value =>
        cases value with
        | val value => exact ⟨inferFuel + 1, hInfer⟩
        | ref carrier under =>
          cases hBinding : bindings under.sourceIndex.down <;> (try cases ‹ExeVal›)
          all_goals simp only [infer, infer.eq_4, CompilerBindings.get, hBinding,
            Option.map, eval.eq_3] at hInfer ⊢
          all_goals first | cases hInfer | exact ⟨inferFuel, hInfer⟩
      | apply fn arg =>
        obtain ⟨input, hFn, hArg⟩ := inferApplySuccess hInfer
        have hFnSafety := ih fn bindings inferFuel (.TFn input typ) hFn
        have hArgSafety := ih arg bindings inferFuel input hArg
        cases hFnEval : eval fn bindings evalFuel <;>
          (try cases ‹Option (Return ExeVal)›) <;>
          (try cases ‹Return ExeVal›) <;> (try cases ‹ExeVal›)
        all_goals simp [hFnEval, Return.isSafe] at hFnSafety
        case outOfFuel =>
          cases eval arg bindings evalFuel <;> simp [eval.eq_4, hFnEval]
        case yield.some.corrupted =>
          cases hArgEval : eval arg bindings evalFuel <;>
            (try cases ‹Option (Return ExeVal)›) <;> (try cases ‹Return ExeVal›) <;>
            simp_all [eval.eq_4, Return.isSafe]
        case yield.some.some.mk context fnValue captured =>
          obtain ⟨fnInferFuel, hFnValue⟩ := hFnSafety
          cases fnInferFuel with
          | zero => simp [infer] at hFnValue
          | succ fnInferFuel =>
            cases fnValue with
            | lit repr =>
              simp only [Val.asTrm, infer, infer.eq_2, Rec.Outcome.yield.injEq] at hFnValue
              cases Option.some.inj hFnValue
            | fn annotation body =>
              cases hArgEval : eval arg bindings evalFuel <;>
                (try cases ‹Option (Return ExeVal)›) <;>
                (try cases ‹Return ExeVal›) <;> (try cases ‹ExeVal›)
              all_goals simp [hArgEval, Return.isSafe] at hArgSafety
              case yield.some.corrupted =>
                simp [eval.eq_4, hFnEval, hArgEval, Return.isSafe]
              case outOfFuel => simp [eval.eq_4, hFnEval, hArgEval]
              case yield.some.some.mk argContext argValue argCaptured =>
                obtain ⟨fnOutput, hBody, hFnType⟩ := inferFnSuccess hFnValue
                rcases Pre.AST.TFn.inj hFnType with ⟨hInput, hOutput⟩
                subst fnOutput
                let bodyBindings := captured.set (context + 1) (.mk argContext argValue argCaptured)
                obtain ⟨bodyFuel, hBodyTarget⟩ := inferReplace (target := bodyBindings)
                  (by
                    intro index inputTyp hSource
                    simp only [bodyBindings, CompilerBindings.get, NatBindings.get] at hSource ⊢
                    split at hSource <;> simp_all [entryFits, Option.map])
                  hBody
                cases hCheck : infer argValue.asTrm argCaptured evalFuel with
                | outOfFuel => simp [eval.eq_4, hFnEval, hArgEval, hCheck, Rec.Outcome.flatMap]
                | yield checked =>
                  obtain ⟨argFuel, hArgValue⟩ := hArgSafety
                  have hTyped := Monotone.termInfer _ _ _ _ _ (Nat.le_max_left argFuel evalFuel) hArgValue
                  have hChecked := Monotone.termInfer _ _ _ _ _ (Nat.le_max_right argFuel evalFuel) hCheck
                  rw [hTyped] at hChecked
                  have hSame : checked = some (resolveType annotation) := by
                    simpa [hInput] using (Rec.Outcome.yield.inj hChecked).symm
                  simpa [eval.eq_4, hFnEval, hArgEval, hCheck, Rec.Outcome.flatMap, hSame, bodyBindings] using
                    ih (body.apply .only) bodyBindings bodyFuel typ hBodyTarget
            | fnPrimitive tOut op =>
              simp only [Val.asTrm, infer.eq_6, Rec.Outcome.yield.injEq] at hFnValue
              rcases hFnValue with ⟨rfl, rfl⟩
              cases hArgEval : eval arg bindings evalFuel <;>
                (try cases ‹Option (Return ExeVal)›) <;>
                (try cases ‹Return ExeVal›) <;> (try cases ‹ExeVal›)
              all_goals simp [hArgEval, Return.isSafe] at hArgSafety
              case yield.some.corrupted => simp [eval.eq_4, hFnEval, hArgEval, Return.isSafe]
              case outOfFuel => simp [eval.eq_4, hFnEval, hArgEval]
              case yield.some.some.mk argContext argValue argCaptured =>
                obtain ⟨argInferFuel, hArgValue⟩ := hArgSafety
                cases argInferFuel with
                | zero => simp [infer] at hArgValue
                | succ argInferFuel =>
                  cases argValue with
                  | lit repr =>
                    simp only [eval.eq_4, hFnEval, hArgEval]
                    cases hCheck : infer (.pure (.val (op repr))) captured evalFuel with
                    | outOfFuel => simp [Rec.Outcome.map]
                    | yield output =>
                      simp only [Rec.Outcome.map]
                      split
                      · rename_i hOutput
                        subst output
                        exact ⟨evalFuel, hCheck⟩
                      · trivial
                  | fn annotation body =>
                    obtain ⟨_, _, hType⟩ := inferFnSuccess hArgValue
                    cases hType
                  | fnPrimitive annotation operation =>
                    simp only [Val.asTrm, infer.eq_6, Rec.Outcome.yield.injEq] at hArgValue
                    cases Option.some.inj hArgValue

/-- A successfully inferred type makes the executable term safe at that type. -/
theorem main : Conjecture.fundamentalMain := by
  intro n trm bindings fuel typ hInfer evalFuel
  have safe := inferEvalSafety trm bindings fuel typ hInfer evalFuel
  cases result : trm.eval bindings evalFuel <;>
    (try cases ‹Option (Return ExeVal)›) <;>
    (try cases ‹Return ExeVal›) <;> (try cases ‹ExeVal›) <;>
    simp_all [Return.isSafe]
  obtain ⟨valueFuel, typed⟩ := safe
  exact ⟨valueFuel, by rw [typed]⟩

/-- If compilation succeeds, the term must be safe. -/
theorem paranoid : Conjecture.fundamentalParanoid := by
  intro n trm bindings fuel
  cases result : trm.infer bindings fuel <;> (try cases ‹Option Typ›) <;>
    first | trivial | exact main trm bindings fuel _ result

end Fundamental

end Lp2lc.Active.STLC.AST
