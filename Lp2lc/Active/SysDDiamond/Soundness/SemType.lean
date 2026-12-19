import «Lp2lc».Active.SysDDiamond.Soundness.Eval

namespace Lp2lc.Active.SysDDiamond

open Util

/-- Each application splits the depth budget between function, argument and body. -/
def safe (post : Nat → ExeVal → Prop) (run : RecOpt ExeVal) (j : Nat) : Prop :=
  ∀ fuel : Nat, 3 ^ fuel ≤ j →
    match run fuel with
    | .outOfFuel => True
    | .yield none => False
    | .yield (some val) => post (j - 3 ^ fuel) val

private def Pre.AST.depth {params label} (node : Pre.AST params label) : Nat :=
  match node with
  | .TAnd left right
  | .TOr left right => max left.depth right.depth + 1
  | .TFn input _ => input.depth + 1
  | _ => 0

/-- Interpret a type at step index `j`. Stored types restart at strictly smaller indices
in the environment captured by their definition. -/
def semVal {depth} (env : ExeBindings) (typ : Typ depth) (j : Nat) (val : ExeVal) : Prop :=
  match typ with
  | .TTop => True
  | .TBot => False
  | .TAnd left right => semVal env left j val ∧ semVal env right j val
  | .TOr left right => semVal env left j val ∨ semVal env right j val
  | .TLit =>
    match val.value with
    | .lit _ => True
    | _ => False
  | .TFn input output =>
    match val.value with
    | .fn _ _ _
    | .fnPrimitive _ _ =>
      ∀ j' ≤ j, ∀ argVal, semVal env input j' argVal →
        safe (λ step resVal => step < j' → semVal (env.set (depth + 1) argVal) (output.apply .only) step resVal)
          (applyVal val argVal) j'
    | _ => False
  | .TOnlyMember lower upper =>
    match val.value with
    | .onlyTypeDef memberTyp =>
      ∀ j' < j, ∀ elemVal,
        (semVal env lower j' elemVal → semVal val.captured memberTyp j' elemVal) ∧
        (semVal val.captured memberTyp j' elemVal → semVal env upper j' elemVal)
    | _ => False
  | .TOnlySelection path =>
    match evalPure env path with
    | some ⟨_, .onlyTypeDef memberTyp, captured⟩ => ∀ j' < j, semVal captured memberTyp j' val
    | _ => False
  | .TLater inner => ∀ j' < j, semVal env inner j' val
termination_by (j, typ.depth)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact .left _ _ (by omega)
    | exact .right _ (by simp [Pre.AST.depth]; omega)
    | cases Nat.lt_or_eq_of_le ‹_› with
      | inl lt => exact .left _ _ lt
      | inr eq => subst eq; exact .right _ (by simp [Pre.AST.depth])

end Lp2lc.Active.SysDDiamond
