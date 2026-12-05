# Defects

- [ ] `eval_certified_vacuous_spec`
    - **Summary:** The signature of `eval_certified` imposes no operational semantics, progress, `Rec.Monotone`, or
      non-spurious-corruption contract linking the returned outcome to `self` and `bindings`. Constant stubs returning
      `.outOfFuel` or `.yield (.corrupted .malformedFnPrimitive)` satisfy the type without evaluating `self`.
    - **Position:** `Lp2lc/Active/DSub/Serial/__Eval_certifiedByInfer.lean` (`CertifiedByInfer.CertifiedVal`,
      `CertifiedByInfer.Result`, `eval_certified`).
    - **Refutation:** Verified in Lean 4 (zero `sorry`, no axioms):

      ```lean
      import «Lp2lc».Active.DSub.Serial.__Eval_certifiedByInfer
      open Lp2lc.Active.DSub Lp2lc.Active.Util

      def vacuousOutOfFuel {n} (self : Trm n) (bindings : ExeBindings := .empty)
          {inferFuel : Nat} {typ : CompilerTyp}
          (_hInfer : self.infer bindings inferFuel = .yield (some typ)) :
          AST.CertifiedByInfer.Result typ :=
        λ _ => .outOfFuel

      def vacuousCorrupted {n} (self : Trm n) (bindings : ExeBindings := .empty)
          {inferFuel : Nat} {typ : CompilerTyp}
          (_hInfer : self.infer bindings inferFuel = .yield (some typ)) :
          AST.CertifiedByInfer.Result typ :=
        λ _ => .yield (.corrupted .malformedFnPrimitive)
      ```

- [ ] `eval_certified_validation_fuel`
    - **Summary:** The primitive literal identity already evaluates to a closure at fuel 1. Its function type needs
      fuel 2 to pass the subtype check, which compares the input and result types with the predecessor fuel.
    - **Position:** `Tests/DSub/Serial/__Eval_certifiedByInferSpec.lean` (the `eval_certified` section).
    - **Refutation:** The primitive literal identity check supplies inference fuel 1 and expects certification to
      complete at evaluation fuel 2. The neighboring value checks use the default inference budget of 64 and
      therefore have enough fuel for validation at evaluation fuel 1.
