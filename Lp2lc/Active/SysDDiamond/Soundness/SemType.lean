import «Lp2lc».Active.SysDDiamond.Soundness.Eval

namespace Lp2lc.Active.SysDDiamond

open Util

/-- Each application splits the depth budget between function, argument and body. -/
def safe (post : Nat → ExeVal → Prop) (run : RecOpt ExeVal) (step : Nat) : Prop :=
  ∀ fuel : Nat, 3 ^ fuel ≤ step →
    match run fuel with
    | .outOfFuel => True
    | .yield none => False
    | .yield (some val) => post (step - 3 ^ fuel) val
    -- TODO: how could you be sure that less than 3 ^ fuel steps is required?

private def Pre.AST.depth {params label} (node : Pre.AST params label) : Nat :=
  match node with
  | .TAnd left right
  | .TOr left right => max left.depth right.depth + 1
  | .TFn input _ => input.depth + 1
  | _ => 0

/-- Interpret a type at step index `step`. Stored types restart at strictly smaller indices
in the environment captured by their definition. -/
def semVal {depth} (env : ExeBindings) (typ : Typ depth) (step : Nat) (val : ExeVal) : Prop :=
  match typ with
  | .TTop => True
  | .TBot => False
  | .TAnd left right => semVal env left step val ∧ semVal env right step val
  | .TOr left right => semVal env left step val ∨ semVal env right step val
  | .TLit =>
    match val.value with
    | .lit _ => True
    | _ => False
  | .TFn input output =>
    match val.value with
    | .fn _ _ _
    | .fnPrimitive _ _ =>
      ∀ callStep ≤ step, ∀ argVal, semVal env input callStep argVal →
        safe (λ resStep resVal => resStep < callStep →
          semVal (env.set (depth + 1) argVal) (output.apply .only) resStep resVal)
          (applyVal val argVal) callStep
    | _ => False
  | .TOnlyMember lower upper =>
    match val.value with
    | .onlyTypeDef memberTyp =>
      ∀ innerStep < step, ∀ elemVal,
        (semVal env lower innerStep elemVal → semVal val.captured memberTyp innerStep elemVal) ∧
        (semVal val.captured memberTyp innerStep elemVal → semVal env upper innerStep elemVal)
    | _ => False
  | .TOnlySelection path =>
    match evalPure env path with
    | some ⟨_, .onlyTypeDef memberTyp, captured⟩ => ∀ innerStep < step, semVal captured memberTyp innerStep val
    | _ => False
  | .TLater inner => ∀ innerStep < step, semVal env inner innerStep val
termination_by (step, typ.depth)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact .left _ _ (by omega)
    | exact .right _ (by simp [Pre.AST.depth]; omega)
    | cases Nat.lt_or_eq_of_le ‹_› with
      | inl lt => exact .left _ _ lt
      | inr eq => subst eq; exact .right _ (by simp [Pre.AST.depth])

end Lp2lc.Active.SysDDiamond
