import «Lp2lc».Active.SysDDiamond.Soundness.Eval

namespace Lp2lc.Active.SysDDiamond

open Util

/-- Each application splits the depth budget between function, argument and body. -/
def safe (Φ : Nat → ExeVal → Prop) (run : RecOpt ExeVal) (j : Nat) : Prop :=
  ∀ k : Nat, 3 ^ k ≤ j →
    match run k with
    | .outOfFuel => True
    | .yield none => False
    | .yield (some v) => Φ (j - 3 ^ k) v

private def Pre.AST.depth {P l} (node : Pre.AST P l) : Nat :=
  match node with
  | .TAnd left right
  | .TOr left right => max left.depth right.depth + 1
  | .TFn input _ => input.depth + 1
  | _ => 0

/-- Interpret a type at step index `j`. Stored types restart at strictly smaller indices
in the environment captured by their definition. -/
def semVal {n} (ρ : ExeBindings) (typ : Typ n) (j : Nat) (v : ExeVal) : Prop :=
  match typ with
  | .TTop => True
  | .TBot => False
  | .TAnd left right => semVal ρ left j v ∧ semVal ρ right j v
  | .TOr left right => semVal ρ left j v ∨ semVal ρ right j v
  | .TLit =>
    match v.value with
    | .lit _ => True
    | _ => False
  | .TFn input output =>
    match v.value with
    | .fn _ _ _
    | .fnPrimitive _ _ =>
      ∀ j' ≤ j, ∀ a, semVal ρ input j' a →
        safe (λ m r => m < j' → semVal (ρ.set (n + 1) a) (output.apply .only) m r) (applyVal v a) j'
    | _ => False
  | .TOnlyMember lower upper =>
    match v.value with
    | .onlyTypeDef S =>
      ∀ j' < j, ∀ w,
        (semVal ρ lower j' w → semVal v.captured S j' w) ∧
        (semVal v.captured S j' w → semVal ρ upper j' w)
    | _ => False
  | .TOnlySelection p =>
    match evalPure ρ p with
    | some ⟨_, .onlyTypeDef S, captured⟩ => ∀ j' < j, semVal captured S j' v
    | _ => False
  | .TLater U => ∀ j' < j, semVal ρ U j' v
termination_by (j, typ.depth)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact .left _ _ (by omega)
    | exact .right _ (by simp [Pre.AST.depth]; omega)
    | cases Nat.lt_or_eq_of_le ‹_› with
      | inl h => exact .left _ _ h
      | inr h => subst h; exact .right _ (by simp [Pre.AST.depth])

end Lp2lc.Active.SysDDiamond
