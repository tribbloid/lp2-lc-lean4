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

- [ ] `subtype_non_transitive_refutes_certified_val`
    - **Summary:** `CompilerTyp.subtype` is not transitive even in `.empty` context: under a `TFn` binder whose
      parameter has bad bounds (e.g. `type M = { type Type >: Boolean <: Nothing }`, or `TBot`, since
      `memberBounds .TBot = (.TTop, .TBot)`), `T1 <: T2` and `T2 <: T3` both yield `true` while `T1 <: T3` never yields
      `true` for any fuel. A pure closed DSub term without `fnPrimitive` (`val ceTerm: T3 = up2(up1(v1))`, where
      `val v1: (x: M) => Boolean = _ => false`, `val up1: ((x: M) => x.Type) => ((x: M) => x.Type) = g => g`, and
      `val up2: ((x: M) => Nothing) => ((x: M) => Nothing) = h => h`) infers `T3` and CBV-reduces to `v1`, which
      provably cannot inhabit `CertifiedVal ⟨0, T3, .empty⟩`. Likewise, single-step beta-reduction breaks `AST.infer`
      preservation (`appBody` under `[1 ↦ v1]` is rejected for all fuel ≥ 4). The same non-transitivity also arises
      using only `TBot` (zero `TOnlyMember`) or using zero `TBot`/`TTop` (`M = { type Type >: Boolean <: (Boolean =>
      Boolean) }`).
    - **Position:** `Lp2lc/Active/DSub/Serial/Infer.lean` (`CompilerTyp.subtype`, `CompilerTyp.memberBounds`) and
      `Lp2lc/Active/DSub/Serial/__Eval_certifiedByInfer.lean` (`CertifiedByInfer.CertifiedVal`, `eval_certified`).
    - **Refutation:** Verified in Lean 4 (zero `sorry`; `ceTerm_infers_T3` uses `[propext, Classical.choice,
      Quot.sound]`, `v1_cannot_be_certified_at_T3` and `appBody_untypable` use `[propext, Quot.sound]`):

      ```lean
      import Batteries.Tactic.OpenPrivate
      import «Lp2lc».Active.DSub.Serial.__Eval_certifiedByInfer
      open Lp2lc.Active.DSub Lp2lc.Active.Util
      open private CompilerTyp.scopeIndex CompilerTyp.bindingIndex CompilerTyp.freshIndex
        CompilerTyp.memberAlias CompilerTyp.combine CompilerTyp.memberBounds
        AST.andThen AST.reference AST.quoteType AST.quoteType.visit AST.captureAliases
        AST.resolveType AST.functionType from Lp2lc.Active.DSub.Serial.Infer

      def M {n : Nat} : Typ n := .TOnlyMember .TLit .TBot
      def T1 {n : Nat} : Typ n := .TFn M (.mk (λ _ => .TLit))
      def T2 {n : Nat} : Typ n := .TFn M (.mk (λ x => .TOnlySelection (.ref x .same)))
      def T3 {n : Nat} : Typ n := .TFn M (.mk (λ _ => .TBot))

      def v1 : Val := .fn M (.mk (λ _ => .pure (.val (.lit "false"))))
      def up1 : Val := .fn T2 (.mk (λ g => .pure (.ref g .same)))
      def up2 {n : Nat} : Val n := .fn T3 (.mk (λ h => .pure (.ref h .same)))
      def ceTerm : Trm := .apply (up2 (n := 0)).asTrm (.apply up1.asTrm v1.asTrm)

      private theorem scopeIndex_eq (self : CompilerTyp) :
          CompilerTyp.scopeIndex self = max self.n (CompilerTyp.bindingIndex self.captured) := by
        cases self; rw [CompilerTyp.scopeIndex]

      private theorem bindingIndex_empty : CompilerTyp.bindingIndex .empty = 0 := by
        rw [CompilerTyp.bindingIndex]

      private theorem bindingIndex_set (prev : NatBindings CompilerTyp) (idx : Nat) (t : CompilerTyp) :
          CompilerTyp.bindingIndex (prev.set idx t) =
            max idx (max (CompilerTyp.scopeIndex t) (CompilerTyp.bindingIndex prev)) := by
        rw [CompilerTyp.bindingIndex]

      private theorem sub_T1_T2 :
          CompilerTyp.subtype ⟨0, T1, .empty⟩ ⟨0, T2, .empty⟩ .empty 6 = .yield true := by
        rw [CompilerTyp.subtype]; simp only [CompilerTyp.freshIndex, scopeIndex_eq, bindingIndex_empty]; rfl

      private theorem sub_T2_T3 :
          CompilerTyp.subtype ⟨0, T2, .empty⟩ ⟨0, T3, .empty⟩ .empty 7 = .yield true := by
        rw [CompilerTyp.subtype]; simp only [CompilerTyp.freshIndex, scopeIndex_eq, bindingIndex_empty]; rfl

      private theorem quote_T2 (n target : Nat) (imports : Option ExeBindings)
          (captured context : NatBindings CompilerTyp) (fresh : Nat)
          (hFresh : CompilerTyp.freshIndex n captured context
            (max target (CompilerTyp.bindingIndex .empty)) = fresh) (k : Nat) :
          AST.quoteType ⟨n, T2, captured⟩ imports context target id .empty (k + 4) = .yield (some T2) := by
        rw [AST.quoteType]; dsimp only [T2, M, Pre.Binder.mk]; rw [AST.quoteType.visit]
        change (AST.quoteType.visit imports (k + 3)
            (λ s i c t nm tc => AST.quoteType s i c t nm tc (k + 3))
            (.TOnlySelection (.ref IndexEncoding.SerialProxy.only .same) : Typ (n + 1))
            (λ _ => IndexEncoding.SerialProxy.only) rfl
            (captured.set (n + 1) (CompilerTyp.memberAlias
              (CompilerTyp.freshIndex n captured context (max target (CompilerTyp.bindingIndex .empty)))))
            (context.set (CompilerTyp.freshIndex n captured context
              (max target (CompilerTyp.bindingIndex .empty))) ⟨target, .TOnlyMember .TLit .TBot, .empty⟩)
            (target + 1)
            (λ i => if i == CompilerTyp.freshIndex n captured context
              (max target (CompilerTyp.bindingIndex .empty)) then target + 1 else id i)
            (NatBindings.empty.set (target + 1) (CompilerTyp.memberAlias
              (CompilerTyp.freshIndex n captured context
                (max target (CompilerTyp.bindingIndex .empty)))))).map
          (Option.map (λ out => (Pre.AST.TFn (.TOnlyMember .TLit .TBot) (.mk (λ _ => out)) : Typ target))) = _
        rw [hFresh]
        have hSub : CompilerTyp.subtype
            ⟨fresh, .TOnlySelection (.ref IndexEncoding.SerialProxy.only .same), .empty⟩
            ⟨fresh, .TOnlySelection (.ref IndexEncoding.SerialProxy.only .same), .empty⟩
            (context.set fresh ⟨target, .TOnlyMember .TLit .TBot, .empty⟩) (k + 3) = .yield true := by
          rw [CompilerTyp.subtype]; simp [NatBindings.get, Parameters.Under.sourceIndex]
        have hStep : AST.quoteType.visit imports (k + 3)
            (λ s i c t nm tc => AST.quoteType s i c t nm tc (k + 3))
            (.TOnlySelection (.ref IndexEncoding.SerialProxy.only .same) : Typ (n + 1))
            (λ _ => IndexEncoding.SerialProxy.only) rfl
            (captured.set (n + 1) (CompilerTyp.memberAlias fresh))
            (context.set fresh ⟨target, .TOnlyMember .TLit .TBot, .empty⟩)
            (target + 1) (λ i => if i == fresh then target + 1 else id i)
            (NatBindings.empty.set (target + 1) (CompilerTyp.memberAlias fresh)) =
            .yield (some (.TOnlySelection (.ref IndexEncoding.SerialProxy.only .same))) := by
          cases imports <;> (
            rw [AST.quoteType.visit]
            simp only [NatBindings.get, ↓reduceIte, CompilerTyp.memberAlias, CompilerTyp.memberBounds,
              AST.andThen, Rec.Outcome.flatMap, Parameters.Under.sourceIndex]
            rw [hSub]; dsimp only [CompilerTyp.combine, Rec.Outcome.flatMap, ↓reduceIte]
            rw [AST.quoteType, AST.quoteType.visit]
            simp only [NatBindings.get, ↓reduceIte, Parameters.Under.sourceIndex, CompilerTyp.memberBounds,
              AST.andThen, Rec.Outcome.flatMap, beq_self_eq_true, AST.reference, Option.map]
            rfl)
        rw [hStep]; rfl

      theorem ceTerm_infers_T3 : ceTerm.infer .empty 8 = .yield (some ⟨0, T3, .empty⟩) := by
        have hV1 : v1.asTrm.infer .empty 6 = .yield (some ⟨0, T1, .empty⟩) := rfl
        have hUp1 : up1.asTrm.infer .empty 6 = .yield (some ⟨0, .TFn T2 (.mk (λ _ => T2)), .empty⟩) := by
          rw [Val.asTrm, up1, AST.infer]
          have hF0 : CompilerTyp.freshIndex 0 (AST.captureAliases .empty) .empty
              (max 0 (CompilerTyp.bindingIndex .empty)) = 1 := by
            simp [AST.captureAliases, CompilerTyp.freshIndex, bindingIndex_empty]
          have hRes : AST.resolveType (n := 0) T2 .empty 6 = .yield (some T2) :=
            quote_T2 0 0 (some .empty) (AST.captureAliases .empty) .empty 1 hF0 2
          simp only [AST.andThen, hRes, Rec.Outcome.flatMap, Pre.Binder.apply, Pre.Binder.mk]
          rw [AST.infer]
          simp only [CompilerBindings.empty, CompilerBindings.breakpoint, CompilerBindings.set,
            CompilerBindings.get, NatBindings.get, Parameters.Under.sourceIndex, ↓reduceIte,
            AST.andThen, Rec.Outcome.flatMap, Rec.Outcome.map, Option.map, Option.orElse]
          have hF1 : CompilerTyp.freshIndex 0 .empty (NatBindings.empty.set 1 ⟨0, T2, .empty⟩)
              (max 1 (CompilerTyp.bindingIndex .empty)) = 2 := by
            simp [CompilerTyp.freshIndex, bindingIndex_set, scopeIndex_eq, bindingIndex_empty]
          have hF2 : CompilerTyp.freshIndex 1 .empty (NatBindings.empty.set 1 ⟨0, T2, .empty⟩)
              (max 1 (CompilerTyp.bindingIndex .empty)) = 2 := by
            simp [CompilerTyp.freshIndex, bindingIndex_set, scopeIndex_eq, bindingIndex_empty]
          rw [quote_T2 0 1 none .empty _ 2 hF1 1]; dsimp only [Rec.Outcome.map, Option.map, Rec.Outcome.flatMap]
          rw [quote_T2 1 1 none .empty _ 2 hF2 2]
        have hUp2 : (up2 (n := 0)).asTrm.infer .empty 7 =
            .yield (some ⟨0, .TFn T3 (.mk (λ _ => T3)), .empty⟩) := rfl
        have hInner : AST.infer (.apply up1.asTrm v1.asTrm : Trm) .empty 7 = .yield (some ⟨0, T2, .empty⟩) := by
          rw [AST.infer]
          simp only [AST.andThen, hUp1, hV1, AST.functionType, Rec.Outcome.flatMap, Rec.Outcome.map,
            Option.map, Pre.Binder.apply, Pre.Binder.mk]
          change (CompilerTyp.subtype ⟨0, T1, .empty⟩ ⟨0, T2, .empty⟩ .empty 6).flatMap _ = _
          rw [sub_T1_T2]
          have hF3 : CompilerTyp.freshIndex 1 (NatBindings.empty.set 1 ⟨0, T1, .empty⟩) .empty
              (max 0 (CompilerTyp.bindingIndex .empty)) = 2 := by
            simp [CompilerTyp.freshIndex, bindingIndex_set, scopeIndex_eq, bindingIndex_empty]
          dsimp only [Rec.Outcome.flatMap, ↓reduceIte, Val.asTrm, CompilerBindings.empty,
            CompilerBindings.breakpoint]
          rw [quote_T2 1 0 none _ .empty 2 hF3 3]; rfl
        rw [ceTerm, AST.infer]
        simp only [AST.andThen, hUp2, hInner, AST.functionType, Rec.Outcome.flatMap, Rec.Outcome.map,
          Option.map, Pre.Binder.apply, Pre.Binder.mk]
        change (CompilerTyp.subtype ⟨0, T2, .empty⟩ ⟨0, T3, .empty⟩ .empty 7).flatMap _ = _
        rw [sub_T2_T3]; rfl

      theorem v1_cannot_be_certified_at_T3 (v : AST.CertifiedByInfer.CertifiedVal ⟨0, T3, .empty⟩)
          (hEq : v.val = ⟨0, v1, .empty⟩) : False := by
        rcases v with ⟨val, inferFuel, hInfer⟩; subst hEq
        cases inferFuel with
        | zero => exact Bool.false_ne_true hInfer
        | succ f =>
          cases f with
          | zero => exact Bool.false_ne_true hInfer
          | succ _ =>
            obtain ⟨subFuel, hSub⟩ := hInfer
            cases subFuel with
            | zero => cases hSub
            | succ f => cases f with
              | zero => cases hSub
              | succ f => cases f with
                | zero => cases hSub
                | succ _ => cases hSub

      def appBody : Trm 1 :=
        .apply up2.asTrm (.pure (.ref IndexEncoding.SerialProxy.only .same))

      def appBodyBindings : ExeBindings := NatBindings.empty.set 1 ⟨0, v1, .empty⟩

      theorem appBody_untypable (fuel : Nat) (actual : CompilerTyp) :
          appBody.infer appBodyBindings fuel ≠ .yield (some actual) := by
        intro h
        cases fuel with
        | zero => cases h
        | succ f => cases f with
          | zero => cases h
          | succ f => cases f with
            | zero => cases h
            | succ f => cases f with
              | zero => cases h
              | succ _ => cases h
      ```

- [ ] `good_bounds_narrowing_refutes_closure_infer`
    - **Summary:** Even with strictly valid good bounds (`L <: U` for every `TOnlyMember L U`) and zero `fnPrimitive`,
      a pure closed DSub term passes `AST.infer` and CBV-reduces in one step to a closure `vRes` whose
      `vRes.value.asTrm.infer vRes.captured` returns `.yield none` for all fuel ≥ 6 (and `.outOfFuel` below 6). In
      Scala: `type A = { type Type >: Nothing <: { type Type = Boolean } }`,
      `val dep = (z: { type Type }) => new { type Type = z.Type }`,
      `val f = (x: A) => (y: x.Type) => { val idX: x.Type => x.Type = u => u; dep(idX(y)) }`,
      `val ceTerm = f(new { type Type = Nothing })`. Before beta-reduction, `memberBounds (x.Type)` follows `A`'s upper
      bound to exact bounds `(.TLit, .TLit)`, so `quoteType` accepts `dep(idX(y))` as `{ type Type = Boolean }`; after
      binding `x ↦ onlyTypeDef .TBot`, `x.Type` narrows to `.TBot`, whose `memberBounds .TBot = (.TTop, .TBot)` fails
      `quoteType`'s exactness check (`TTop <: TBot`). Hence `(vRes.value.asTrm.infer vRes.captured).isDecidable P` is
      `False` for every predicate `P`, refuting `CertifiedVal` independently of subtyping transitivity.
    - **Position:** `Lp2lc/Active/DSub/Serial/Infer.lean` (`CompilerTyp.memberBounds`, `AST.quoteType`, `AST.infer`) and
      `Lp2lc/Active/DSub/Serial/__Eval_certifiedByInfer.lean` (`CertifiedByInfer.CertifiedVal`, `eval_certified`).
    - **Refutation:** Verified in Lean 4 (zero `sorry`, depending only on `[propext, Quot.sound]`):

      ```lean
      import «Lp2lc».Active.DSub.Serial.__Eval_certifiedByInfer
      open Lp2lc.Active.DSub Lp2lc.Active.Util

      def A {n : Nat} : Typ n := .TOnlyMember .TBot (.TOnlyMember .TLit .TLit)
      def Abstract {n : Nat} : Typ n := .TOnlyMember .TBot .TTop

      def dependentType {n : Nat} : Trm n :=
        .pure (.val (.fn Abstract (.mk (λ z =>
          .pure (.val (.onlyTypeDef (.TOnlySelection (.ref z .same))))))))

      def bodyOfF : Val 1 :=
        .fn (.TOnlySelection (.ref (P' := { B := String, I := IndexEncoding.Serial, index := ⟨1⟩ })
            .only .same))
          (.mk (λ y =>
            let idX : Trm 2 :=
              .pure (.val (.fn (.TOnlySelection
                  (.ref (P' := { B := String, I := IndexEncoding.Serial, index := ⟨1⟩ })
                    .only (.lower .same)))
                (.mk (λ u => .pure (.ref u .same)))))
            .apply dependentType (.apply idX (.pure (.ref y .same)))))

      def ceTerm : Trm := .apply (.pure (.val (.fn A (.mk (λ _ => bodyOfF.asTrm)))))
        (.pure (.val (.onlyTypeDef .TBot)))

      def vRes : ExeVal := ⟨1, bodyOfF, NatBindings.empty.set 1 ⟨0, .onlyTypeDef .TBot, .empty⟩⟩

      theorem A_has_good_bounds :
          CompilerTyp.subtype ⟨0, .TBot, .empty⟩ ⟨0, .TOnlyMember .TLit .TLit, .empty⟩ .empty 1 =
            .yield true := rfl

      theorem ceTerm_infers :
          ceTerm.infer .empty 12 =
            .yield (some ⟨0, .TFn .TBot (.mk (λ _ => .TOnlyMember .TLit .TLit)), .empty⟩) := rfl

      theorem vRes_untypable (fuel : Nat) (actual : CompilerTyp) :
          vRes.value.asTrm.infer vRes.captured fuel ≠ .yield (some actual) := by
        intro h
        cases fuel with
        | zero => cases h
        | succ f => cases f with
          | zero => cases h
          | succ f => cases f with
            | zero => cases h
            | succ f => cases f with
              | zero => cases h
              | succ f => cases f with
                | zero => cases h
                | succ f => cases f with
                  | zero => cases h
                  | succ _ => cases h

      theorem vRes_never_decidable (P : CompilerTyp → Prop) :
          ¬ (vRes.value.asTrm.infer vRes.captured).isDecidable P := by
        rintro ⟨fuel, h⟩
        cases hInf : vRes.value.asTrm.infer vRes.captured fuel with
        | outOfFuel => rw [hInf] at h; exact Bool.false_ne_true h
        | yield opt =>
          cases opt with
          | none => rw [hInf] at h; exact Bool.false_ne_true h
          | some actual => exact vRes_untypable fuel actual hInf
      ```

- [ ] `eval_certified_spec_value_fuel_contradiction`
    - **Summary:** `Tests/DSub/Serial/__Eval_certifiedByInferSpec.lean` requires `primitiveLiteralIdFn.erasedEval
      .empty 1 1 = .outOfFuel` and `.yield (some (.some ...))` at fuel 2, even though `primitiveLiteralIdFn` is already
      a `.pure (.val ...)` value and the adjacent checks expect `.pure (.val ...)` values (`vFalse.asTrm`,
      `primitiveIdFn`) to succeed at fuel 1.
    - **Position:** `Tests/DSub/Serial/__Eval_certifiedByInferSpec.lean` (lines 50–60).
    - **Refutation:** Compare lines 51–56 (`primitiveLiteralIdFn.erasedEval .empty 1` asserted `.outOfFuel` at fuel 1)
      with lines 58 and 60 (`vFalse.asTrm.evalShouldYield 1 vFalse` and `primitiveIdFn.evalShouldYield 1 Val.idFn`), all
      of which are `.pure (.val ...)` forms in `Tests/DSub/TrmDemo.lean`.
