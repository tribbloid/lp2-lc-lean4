import Batteries.Tactic.OpenPrivate

import «Lp2lc».Active.DTLC.Serial.Infer

namespace Lp2lc.Active.DTLC.AST

open Lp2lc.Active.Util

-- Normalization and equality proofs reuse the private structural matcher from `Infer`.
open private typeMatches from Lp2lc.Active.DTLC.Serial.Infer

@[match_pattern] private abbrev bind := @Pre.Binder.mk

namespace Monotone

/-- Every completed inference result is preserved when fuel increases. -/
private theorem termInfer {n} (trm : Trm n) (bindings : CompilerBindings) :
    (infer trm bindings).Monotone := by
  intro less more result hFuel hInfer
  induction less generalizing n trm bindings more result with
  | zero => cases hInfer
  | succ fuel ih =>
    cases more with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hFuel)
    | succ more =>
      replace hFuel := Nat.le_of_succ_le_succ hFuel
      have hSame {a b : Typ} : ∀ eqResult,
          a.sameType b fuel = .yield eqResult →
            a.sameType b more = .yield eqResult := by
        cases fuel <;> cases more <;> simp_all [sameType]
      cases trm <;> try cases ‹Pure n› <;> try cases ‹Val n›
      all_goals
        simp only [infer.eq_2, infer.eq_3, infer.eq_4, infer.eq_5, infer.eq_6,
          Rec.Outcome.map, Rec.Outcome.flatMap] at hInfer ⊢
        repeat split at hInfer
        all_goals simp_all

end Monotone

/-- Reindexing a type twice has the same result as reindexing it directly. -/
theorem resolveTypeResolve : Conjecture.resolveTypeResolve := by
  let rec go {P l} (self : Pre.AST P l) (get : ∀ index, P.I.getRefType index) (middle target : Nat) :
      resolveType (resolveType self get middle) (λ _ => .only) target = resolveType self get target := by
    match self with
    | .TFn input (bind output) =>
      exact congr (congrArg Pre.AST.TFn (go input get middle target))
        (congrArg Pre.Binder.mk (funext (λ _ =>
          go (output (get P.Next.index)) get (middle + 1) (target + 1))))
    | .TLit
    | .lit _
    | .fn _ _
    | .fnPrimitive _ _
    | .ref _ _
    | .val _
    | .pure _
    | .apply _ _ => rfl
  termination_by structural self
  exact @go

/-- A successful structural comparison gives equal types in any common context. -/
private theorem typeMatchesEq {P l m} (self : Pre.AST P l) (other : Typ m)
    (get : ∀ index, P.I.getRefType index) (target : Nat) (h : typeMatches self other get = true) :
    resolveType self get target = resolveType other (λ _ => .only) target := by
  match self with
  | .TFn input (bind output) =>
    cases other with
    | TLit => cases h
    | TFn otherInput otherOutput =>
      cases otherOutput
      rename_i otherOutput
      change typeMatches input otherInput get &&
        typeMatches (output (get P.Next.index)) (otherOutput .only) get = true at h
      have hBoth := Bool.and_eq_true_iff.mp h
      exact congr (congrArg Pre.AST.TFn (typeMatchesEq input otherInput get target hBoth.1))
        (congrArg Pre.Binder.mk (funext (λ _ =>
          typeMatchesEq (output (get P.Next.index)) (otherOutput .only) get (target + 1) hBoth.2)))
  | .TLit => cases other <;> first | rfl | cases h
  | .lit _
  | .fn _ _
  | .fnPrimitive _ _
  | .ref _ _
  | .val _
  | .pure _
  | .apply _ _ => cases h
termination_by structural self

/-- The public comparison certifies equality after reindexing to context zero. -/
private theorem sameTypeEq {n m fuel} {self : Typ n} {other : Typ m}
    (h : self.sameType other fuel = .yield true) :
    resolveType self (λ _ => .only) = resolveType other (λ _ => .only) := by
  cases fuel with
  | zero => cases h
  | succ fuel => exact typeMatchesEq self other (λ _ => .only) 0 (Rec.Outcome.yield.inj h)

/-- Normalizing the same source type to two contexts preserves structural equality. -/
private theorem typeMatchesResolve {P l} (self : Pre.AST P l) (get : ∀ index, P.I.getRefType index)
    (left right : Nat) :
    typeMatches (resolveType self get left) (resolveType self get right) (λ _ => .only) = true := by
  match self with
  | .TFn input (bind output) =>
    change typeMatches (resolveType input get left) (resolveType input get right) (λ _ => .only) &&
      typeMatches (resolveType (output (get P.Next.index)) get (left + 1))
        (resolveType (output (get P.Next.index)) get (right + 1)) (λ _ => .only) = true
    rw [typeMatchesResolve input get left right,
      typeMatchesResolve (output (get P.Next.index)) get (left + 1) (right + 1)]
    rfl
  | .TLit
  | .lit _
  | .fn _ _
  | .fnPrimitive _ _
  | .ref _ _
  | .val _
  | .pure _
  | .apply _ _ => rfl
termination_by structural self

/-- Canonical function types remain unchanged by normalization. -/
private theorem functionTypeNormalized {n m} (input : Typ n) (output : Typ m) :
    resolveType (functionType input output) (λ _ => .only) = functionType input output :=
  congr (congrArg Pre.AST.TFn (resolveTypeResolve input (λ _ => .only) 0 0))
    (congrArg Pre.Binder.mk (funext (λ _ => resolveTypeResolve output (λ _ => .only) 1 1)))

/-- Inference always returns types already normalized to context zero. -/
theorem inferNormalized : Conjecture.inferNormalized := by
  intro n fuel typ entries trm hInfer
  induction fuel generalizing n trm entries typ with
  | zero => cases hInfer
  | succ fuel ih =>
    cases trm with
    | pure value =>
      cases value with
      | val value =>
        cases value with
        | lit repr => cases hInfer; rfl
        | fn input body =>
          cases hBody : infer (body.apply .only) (entries.set (n + 1) ⟨n, input, .empty⟩) fuel <;>
            (try cases ‹Option Typ›) <;> simp_all [infer.eq_3, Rec.Outcome.map, Option.map]
          cases hInfer
          exact functionTypeNormalized _ _
        | fnPrimitive output op =>
          cases hInfer
          exact functionTypeNormalized _ _
      | ref carrier under =>
        simp only [infer.eq_5] at hInfer
        split at hInfer
        · rename_i context input captured hEntry
          cases Option.some.inj (Rec.Outcome.yield.inj hInfer)
          exact resolveTypeResolve input (λ _ => .only) 0 0
        · exact ih hInfer
        · cases hInfer
    | apply fn arg =>
      simp only [infer.eq_6, Rec.Outcome.flatMap] at hInfer
      repeat split at hInfer
      all_goals try cases hInfer
      exact resolveTypeResolve _ _ 0 0

/-- The input of a successfully inferred function type is already normalized. -/
private theorem inferInputNormalized {n fuel entries} {trm : Trm n} {input} {output}
    (hInfer : infer trm entries fuel = .yield (some (.TFn input output))) :
    resolveType input (λ _ => .only) = input := by
  have hNormal := inferNormalized hInfer
  cases output
  exact (Pre.AST.TFn.inj hNormal).1

/-- Successful application inference exposes the callee and argument evidence. -/
theorem inferApplySuccess : Conjecture.inferApplySuccess := by
  intro n fuel typ entries fn arg hInfer
  simp only [infer.eq_6] at hInfer
  split at hInfer
  · rename_i input output argType hFn hArg
    have hNormalArg := inferNormalized hArg
    have hInput := inferInputNormalized hFn
    cases hSame : argType.sameType input fuel with
    | outOfFuel => simp [hSame, Rec.Outcome.flatMap] at hInfer
    | yield accepted =>
      cases accepted with
      | false => simp [hSame, Rec.Outcome.flatMap] at hInfer
      | true =>
        have hEq := sameTypeEq hSame
        rw [hNormalArg, hInput] at hEq
        subst argType
        simp only [hSame, Rec.Outcome.flatMap, ite_true, Rec.Outcome.yield.injEq] at hInfer
        exact ⟨_, _, hFn, hArg, (Option.some.inj hInfer).symm⟩
  all_goals cases hInfer

/-- Successful lambda inference exposes its body type and canonical function type. -/
theorem inferFnSuccess : Conjecture.inferFnSuccess := by
  intro n fuel typ entries input body hInfer
  cases hBody : infer (body.apply .only) (entries.set (n + 1) ⟨n, input, .empty⟩) fuel <;>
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
        | fnPrimitive _ _ => exact ⟨fuel + 1, by simpa only [infer.eq_4] using hInfer⟩
      | ref carrier under =>
        obtain ⟨targetFuel, hTarget⟩ := hReplace under.sourceIndex.down typ
          ⟨fuel, by
            simp only [infer.eq_5] at hInfer
            split at hInfer <;> simp_all⟩
        exact ⟨targetFuel + 1, by
          simp only [infer.eq_5]
          split <;> simp_all [entryFits]⟩
    | apply fn arg =>
      obtain ⟨input, output, hFn, hArg, rfl⟩ := inferApplySuccess hInfer
      obtain ⟨fnFuel, hFnTarget⟩ := ih hReplace hFn
      obtain ⟨argFuel, hArgTarget⟩ := ih hReplace hArg
      let budget := max (max fnFuel argFuel) 1
      have hFnMore := Monotone.termInfer fn target fnFuel budget _
        (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hFnTarget
      have hArgMore := Monotone.termInfer arg target argFuel budget _
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hArgTarget
      exact ⟨budget + 1, by
        rw [infer.eq_6, hFnMore, hArgMore]
        have hNormal := inferInputNormalized hFnTarget
        have hMatch := typeMatchesResolve input (λ _ => .only) 0 0
        rw [hNormal] at hMatch
        have hSame : sameType input input budget = .yield true := by
          have hPositive : 0 < budget := by dsimp [budget]; omega
          cases hBudget : budget with
          | zero => rw [hBudget] at hPositive; contradiction
          | succ budget' => exact congrArg Rec.Outcome.yield hMatch
        simp only [hSame, Rec.Outcome.flatMap, ite_true]⟩

/-- A completed runtime type check gives exact inference evidence for the normalized annotation. -/
theorem hasTypeSound : Conjecture.hasTypeSound := by
  intro n fuel value expected h
  cases hActual : value.value.asTrm.infer value.captured fuel with
  | outOfFuel => simp [hasType, hActual, Rec.Outcome.flatMap] at h
  | yield result =>
    cases result with
    | none => simp [hasType, hActual, Rec.Outcome.flatMap] at h
    | some actual =>
      have hSame : actual.sameType expected fuel = .yield true := by
        simpa only [hasType, hActual, Rec.Outcome.flatMap] using h
      have hEq := sameTypeEq hSame
      rw [inferNormalized hActual] at hEq
      simp only [hEq]

end Lp2lc.Active.DTLC.AST
