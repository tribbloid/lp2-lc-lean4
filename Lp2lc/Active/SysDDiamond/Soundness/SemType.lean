import Iris.BI.SIProp

import «Lp2lc».Active.SysDDiamond.Soundness.Eval

namespace Lp2lc.Active.Util.RecOpt

open Iris Iris.BI

local stepindex Nat

/-- Step-indexed operational safety of a fuel-bounded computation `run` with postcondition `post`.
Each application splits the fuel budget between function, argument, and body, so fuel depth `fuel` consumes
`3 ^ fuel` steps[^dot-iris].

[^dot-iris]: Corresponds to weakest precondition `wp` (`WP e {{ Φ }}`, `theories/pure_program_logic/weakestpre.v`) and
`interp_expr` (`sE⟦ τ ⟧`, `theories/iris_extra/lty.v`) in `Blaisorblade/dot-iris` v1.0. -/
def isSafe (run : RecOpt SysDDiamond.ExeVal) (post : SysDDiamond.ExeVal → SiProp) : SiProp where
  holds step := ∀ fuel : Nat,
    3 ^ fuel ≤ step →
      match run fuel with
      | .outOfFuel => True
      | .yield none => False
      | .yield (some val) => (post val).holds (step - 3 ^ fuel)
  closed := by sorry

end Lp2lc.Active.Util.RecOpt

namespace Lp2lc.Active.SysDDiamond

open Iris Iris.BI

local stepindex Nat

/-- Guards a step-indexed proposition at `step` by returning `True` at step zero and invoking `body` at `nextStep < step`
to support well-founded recursion over the step index. -/
private def atNextStep (step : Nat) (body : (nextStep : Nat) → nextStep < step → SiProp) : SiProp :=
  match step with
  | 0 => iprop(True)
  | nextStep + 1 => body nextStep (Nat.lt_succ_self nextStep)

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

/-- Singleton identity compares local binders by their position inside the value and free references
by their captured values. Folding the closure builds a comparison for each slot, but only referenced
slots constrain equality. Unresolved references inside open syntax retain their slot number. -/
def ExeVal.sameValue (left right : ExeVal) : Prop :=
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

namespace Typ

/-- Interprets a type `typ` as a step-indexed value predicate up to step index `step`. Stored types and function bodies
restart at strictly smaller indices in the environment captured by their definition. -/
private def isSemanticallySatisfiedUpTo {serial} (typ : Typ serial) (step : Nat) (env : ExeBindings)
    (val : ExeVal) : SiProp :=
  match typ with
  | .TTop => iprop(True)
  | .TBot => iprop(False)
  | .TAnd left right =>
    iprop(isSemanticallySatisfiedUpTo left step env val ∧ isSemanticallySatisfiedUpTo right step env val)
  | .TOr left right =>
    iprop(isSemanticallySatisfiedUpTo left step env val ∨ isSemanticallySatisfiedUpTo right step env val)
  | .TLit =>
    match val.value with
    | .lit _ => iprop(True)
    | _ => iprop(False)
  | .TFn input output =>
    match val.value with
    | .fn _ _ _
    | .fnPrimitive _ _ =>
      atNextStep step (λ nextStep _ => iprop(∀ argVal,
        isSemanticallySatisfiedUpTo input step env argVal →
          (val.apply argVal).isSafe
            (isSemanticallySatisfiedUpTo (output.apply .only) nextStep (env.set (serial + 1) argVal))))
    | _ => iprop(False)
  | .TOnlyMember lower upper =>
    match val.value with
    | .onlyTypeDef memberTyp =>
      atNextStep step (λ nextStep _ =>
        let exact := isSemanticallySatisfiedUpTo memberTyp nextStep val.captured
        iprop(▷ ∀ elemVal,
          (isSemanticallySatisfiedUpTo lower nextStep env elemVal → exact elemVal) ∧
            (exact elemVal → isSemanticallySatisfiedUpTo upper nextStep env elemVal)))
    | _ => iprop(False)
  | .TOnlySelection path =>
    match Pure.evaluate path env with
    | some ⟨_, .onlyTypeDef memberTyp, captured⟩ =>
      atNextStep step (λ nextStep _ => iprop(▷ (isSemanticallySatisfiedUpTo memberTyp nextStep captured val)))
    | _ => iprop(False)
  | .TSingleton path =>
    match Pure.evaluate path env with
    | some expected => iprop(⌜expected.sameValue val⌝)
    | none => iprop(False)
  | .TLater inner => atNextStep step (λ nextStep _ => iprop(▷ (isSemanticallySatisfiedUpTo inner nextStep env val)))

end Typ

/-- Step-indexed membership of `val` in `typ`. Free paths in the expected type resolve in its own captured
bindings, independently of the bindings captured by `val`[^dot-iris].

[^dot-iris]: Corresponds to `pty_interp` (`V⟦ T ⟧`) in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/lr/dot_lty.v`,
`theories/Dot/lr/unary_lr.v`). -/
def ExeTyp.isSemanticallySatisfiedBy {serial} (typ : ExeTyp serial) (val : ExeVal) : SiProp where
  holds step := (typ.value.isSemanticallySatisfiedUpTo step typ.captured val).holds step
  closed := by sorry

end Lp2lc.Active.SysDDiamond
