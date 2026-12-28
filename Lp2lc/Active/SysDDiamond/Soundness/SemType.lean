import «Lp2lc».Active.SysDDiamond.Soundness.Eval

namespace Lp2lc.Active.Util.RecOpt

/-- Step-indexed operational safety of a fuel-bounded computation `run` with postcondition `post` at step index `step`.
Each application splits the fuel budget between function, argument, and body, so fuel depth `fuel` consumes
`3 ^ fuel` steps[^dot-iris].

[^dot-iris]: Corresponds to weakest precondition `wp` (`WP e {{ Φ }}`, `theories/pure_program_logic/weakestpre.v`) and
`interp_expr` (`sE⟦ τ ⟧`, `theories/iris_extra/lty.v`) in `Blaisorblade/dot-iris` v1.0. -/
def isSafe (run : RecOpt SysDDiamond.ExeVal) (post : SysDDiamond.ExeVal → Nat → Prop) (step : Nat) : Prop :=
  ∀ fuel : Nat,
    3 ^ fuel ≤ step →
      match run fuel with
      | .outOfFuel => True
      | .yield none => False
      | .yield (some val) => post val (step - 3 ^ fuel)

end Lp2lc.Active.Util.RecOpt

namespace Lp2lc.Active.SysDDiamond

namespace Pre

mutual

/-- Compare syntax under a correspondence between reference slots. Opening binders at their serial
proxies exposes all references, including those in annotations and every primitive result. -/
private def AST.sameSyntax {params serial label} (left : AST params label) (right : SysDDiamond.AST serial label)
    (get : ∀ index, params.I.getTRef index) (encode : (repr : params.B) → String)
    (related : (source : params.I.Index) → (target : Nat) → Prop) : Prop :=
  match left, right with
  | .TTop, .TTop
  | .TBot, .TBot
  | .TLit, .TLit => True
  | .lit first, .lit second => encode first = second
  | .ref _ first, .ref _ second => related first.sourceIndex second.sourceIndex.down
  | .TAnd left₁ left₂, .TAnd right₁ right₂
  | .TOr left₁ left₂, .TOr right₁ right₂
  | .TOnlyMember left₁ left₂, .TOnlyMember right₁ right₂
  | .apply left₁ left₂, .apply right₁ right₂ =>
    left₁.sameSyntax right₁ get encode related ∧ left₂.sameSyntax right₂ get encode related
  | .TOnlySelection first, .TOnlySelection second
  | .TSingleton first, .TSingleton second
  | .onlyTypeDef first, .onlyTypeDef second
  | .val first, .val second
  | .pure first, .pure second
  | .TLater first, .TLater second
  | .skip first, .skip second => first.sameSyntax second get encode related
  | .TFn input₁ output₁, .TFn input₂ output₂ =>
    input₁.sameSyntax input₂ get encode related ∧ output₁.sameSyntax output₂ get encode related
  | .fn input₁ output₁ body₁, .fn input₂ output₂ body₂ =>
    input₁.sameSyntax input₂ get encode related ∧ output₁.sameSyntax output₂ get encode related ∧
    body₁.sameSyntax body₂ get encode related
  | .fnPrimitive output₁ operation₁, .fnPrimitive output₂ operation₂ =>
    output₁.sameSyntax output₂ get encode related ∧ ∀ repr,
      (operation₁ repr).sameSyntax (operation₂ (encode repr)) get encode related
  | _, _ => False

/-- Compare both bodies at the next binder, keeping the original correspondence for free references. -/
private def Binded.sameSyntax {params serial label} (left : Binded params label)
    (right : SysDDiamond.Binded serial label) (get : ∀ index, params.I.getTRef index)
    (encode : (repr : params.B) → String) (related : (source : params.I.Index) → (target : Nat) → Prop) : Prop :=
  match left with
  | .mk body => (body (get params.Next.index)).sameSyntax (right.apply .only) get encode related

end

end Pre

namespace ExeVal

/-- Singleton identity compares local binders by their position inside the value and free references
by their captured values. Folding the closure builds a comparison for each slot, but only referenced
slots constrain equality. Unresolved references inside open syntax retain their slot number. -/
def sameValue (left right : ExeVal) : Prop :=
  left.recOn (motive_1 := λ _ => ExeVal → Prop) (motive_2 := λ _ => Util.NatBindings (ExeVal → Prop))
    (λ serial value _ captured other =>
      value.sameSyntax other.value (λ _ => .only) id (λ source target =>
        match source.down - serial, target - other.serial with
        | 0, 0 =>
          match captured source.down, other.captured target with
          | some compare, some found => compare found
          | none, none => source.down = target
          | _, _ => False
        | first, second => first = second))
    .empty (λ _ index _ previous compare => previous.set index compare) right

attribute [local wf_preprocess] Util.RecOpt.isSafe.eq_def

/-- Step-indexed membership of `val` in `typ` at step index `step`. Free paths in the expected type resolve in its own
captured bindings, independently of the bindings captured by `val`. Keeping `val` and `step` last lets
`canInhabit typ` serve directly as a postcondition[^dot-iris].

[^dot-iris]: Corresponds to `pty_interp` (`V⟦ T ⟧`) in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/lr/dot_lty.v`,
`theories/Dot/lr/unary_lr.v`). -/
def canInhabit (typ : ExeTyp) (val : ExeVal) (step : Nat) : Prop :=
  match typ with
  | ⟨_, .TTop, _⟩ => True
  | ⟨_, .TBot, _⟩ => False
  | ⟨_, .TAnd left right, env⟩ =>
    val.canInhabit ⟨_, left, env⟩ step ∧ val.canInhabit ⟨_, right, env⟩ step
  | ⟨_, .TOr left right, env⟩ =>
    val.canInhabit ⟨_, left, env⟩ step ∨ val.canInhabit ⟨_, right, env⟩ step
  | ⟨_, .TLit, _⟩ =>
    match val.value with
    | .lit _ => True
    | _ => False
  | ⟨serial, .TFn input output, env⟩ =>
    match val.value with
    | .fn _ _ _
    | .fnPrimitive _ _ =>
      ∀ argVal subStep,
        subStep ≤ step →
          argVal.canInhabit ⟨_, input, env⟩ subStep →
            (val.apply argVal).isSafe
              (ExeVal.canInhabit ⟨_, output.apply .only, env.set (serial + 1) argVal⟩) subStep
    | _ => False
  | ⟨_, .TOnlyMember lower upper, env⟩ =>
    match val.value with
    | .onlyTypeDef memberTyp =>
      ∀ (elemVal : ExeVal) subStep,
        subStep < step →
          (elemVal.canInhabit ⟨_, lower, env⟩ subStep →
            elemVal.canInhabit ⟨_, memberTyp, val.captured⟩ subStep) ∧
          (elemVal.canInhabit ⟨_, memberTyp, val.captured⟩ subStep →
            elemVal.canInhabit ⟨_, upper, env⟩ subStep)
    | _ => False
  | ⟨_, .TOnlySelection path, env⟩ =>
    match Pure.evaluate path env with
    | some ⟨_, .onlyTypeDef memberTyp, captured⟩ =>
      ∀ nextStep,
        nextStep < step →
          val.canInhabit ⟨_, memberTyp, captured⟩ nextStep
    | _ => False
  | ⟨_, .TSingleton path, env⟩ =>
    match Pure.evaluate path env with
    | some expected => expected.sameValue val
    | none => False
  | ⟨_, .TLater inner, env⟩ =>
    ∀ nextStep,
      nextStep < step →
        val.canInhabit ⟨_, inner, env⟩ nextStep
termination_by (step, sizeOf typ.value)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (have positiveBudget : 1 ≤ 3 ^ fuel := Nat.one_le_pow fuel 3 (by decide)
       exact Prod.Lex.left _ _ (by omega))
    | exact Prod.Lex.left _ _ (by omega)
    | (rcases Nat.lt_or_eq_of_le ‹subStep ≤ step› with stepStrict | rfl
       · exact Prod.Lex.left _ _ stepStrict
       · exact Prod.Lex.right _ (by decreasing_trivial))
    | exact Prod.Lex.right _ (by decreasing_trivial)

end ExeVal

end Lp2lc.Active.SysDDiamond
