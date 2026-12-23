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
private def _root_.Nat.atNextStep (step : Nat) (body : (nextStep : Nat) → nextStep < step → SiProp) : SiProp :=
  match step with
  | 0 => iprop(True)
  | nextStep + 1 => body nextStep (Nat.lt_succ_self nextStep)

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
      step.atNextStep (λ nextStep _ => iprop(∀ argVal,
        isSemanticallySatisfiedUpTo input step env argVal →
          (val.apply argVal).isSafe
            (isSemanticallySatisfiedUpTo (output.apply .only) nextStep (env.set (serial + 1) argVal))))
    | _ => iprop(False)
  | .TOnlyMember lower upper =>
    match val.value with
    | .onlyTypeDef memberTyp =>
      step.atNextStep (λ nextStep _ =>
        let exact := isSemanticallySatisfiedUpTo memberTyp nextStep val.captured
        iprop(▷ ∀ elemVal,
          (isSemanticallySatisfiedUpTo lower nextStep env elemVal → exact elemVal) ∧
            (exact elemVal → isSemanticallySatisfiedUpTo upper nextStep env elemVal)))
    | _ => iprop(False)
  | .TOnlySelection path =>
    match Pure.evaluate path env with
    | some ⟨_, .onlyTypeDef memberTyp, captured⟩ =>
      step.atNextStep (λ nextStep _ => iprop(▷ (isSemanticallySatisfiedUpTo memberTyp nextStep captured val)))
    | _ => iprop(False)
  | .TLater inner => step.atNextStep (λ nextStep _ => iprop(▷ (isSemanticallySatisfiedUpTo inner nextStep env val)))

end Typ

/-- Step-indexed membership of `val` in `typ`. Free paths in the expected type resolve in its own captured
bindings, independently of the bindings captured by `val`[^dot-iris].

[^dot-iris]: Corresponds to `pty_interp` (`V⟦ T ⟧`) in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/lr/dot_lty.v`,
`theories/Dot/lr/unary_lr.v`). -/
def ExeTyp.isSemanticallySatisfiedBy {serial} (typ : ExeTyp serial) (val : ExeVal) : SiProp where
  holds step := (typ.value.isSemanticallySatisfiedUpTo step typ.captured val).holds step
  closed := by sorry

end Lp2lc.Active.SysDDiamond
