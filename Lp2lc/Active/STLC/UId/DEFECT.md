# Defects

- [ ] `uidRefs_buildEnv_inconsistent`
    - **Summary:** The combined hypotheses `{refs : UIdRefs} [build : BuildEnv refs]` are logically inconsistent and
      construct `False` by Cantor's diagonal argument, rendering `Root.Trm.Monotone.termInfer`,
      `Root.Trm.Monotone.termEval`, and `Conjecture.fundamentalMain` vacuously true.
    - **Position:** `Lp2lc/Active/STLC/UId/Infra.lean` (`UIdRefs`, `BuildEnv`), `Lp2lc/Active/STLC/UId/Proof/Infer.lean`
      (`Root.Trm.Monotone.termInfer`), `Lp2lc/Active/STLC/UId/Proof/Eval.lean` (`Root.Trm.Monotone.termEval`), and
      `Lp2lc/Active/STLC/UId/Eval.lean` (`Conjecture.fundamentalMain`). Because `Pre.Binder` under `IndexEncoding.FreeOrUnit`
      stores a raw Lean function
      `(refs.UId ⊕ Unit) → Pre.AST refs.base.P.Next .trm` inside `refs.base.Val`, `refs.UId → Bool` injects into
      `refs.base.Val`, contradicting the surjectivity of `refs.uid2both.get : refs.UId → refs.base.Typ ⊕ refs.base.Val`
      enforced by `build.uid2bothCtx : KVEquiv refs.uid2both`.
    - **Refutation:** Verified in Lean 4 (depending only on `propext`):

      ```lean
      import «Lp2lc».Active.STLC.UId.Infra
      open Lp2lc.Active.STLC

      theorem uidRefs_buildEnv_inconsistent (refs : UIdRefs) [build : BuildEnv refs] : False := by
        let tTrue : Pre.AST refs.base.P.Next .trm := .pure (.val (.lit ""))
        let tFalse : Pre.AST refs.base.P.Next .trm :=
          .pure (.val (.fnPrimitive .TLit (λ _ => .lit "")))
        let encode (p : refs.UId → Bool) : refs.base.Val :=
          .fn .TLit (.mk (λ (x : refs.UId ⊕ Unit) =>
            match x with
            | .inl u =>
              match p u with
              | true => tTrue
              | false => tFalse
            | .inr () => tFalse))
        let diag (u : refs.UId) : Bool :=
          match refs.uid2both.get u with
          | .inr (.fn _ body) =>
            match Pre.Binder.apply body (Sum.inl u) with
            | .pure (.val (.lit _)) => false
            | _ => true
          | _ => true
        let d : refs.UId := build.uid2bothCtx.inv (.inr (encode diag))
        have hGet : refs.uid2both.get d = .inr (encode diag) :=
          build.uid2bothCtx.rightInv _
        have hSelf : diag d = !diag d := by
          change (match refs.uid2both.get d with
            | .inr (.fn _ body) =>
              match Pre.Binder.apply body (Sum.inl d) with
              | .pure (.val (.lit _)) => false
              | _ => true
            | _ => true) = !diag d
          rw [hGet]
          dsimp [encode, tTrue, tFalse, Pre.Binder.apply, Pre.Binder.mk]
          cases diag d <;> rfl
        cases h : diag d
        · rw [h] at hSelf; cases hSelf
        · rw [h] at hSelf; cases hSelf
      ```
