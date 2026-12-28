import Iris.BI.SIProp

import «Lp2lc».Active.SysDDiamond.Soundness.SemTyping
import «Lp2lc».Active.SysDDiamond.Soundness.Proof.SemType

open Iris Iris.BI

local stepindex Nat

namespace Lp2lc.Active.SysDDiamond.ExeBindings

/-- Downward closure of `ExeBindings.canInhabit` in the step index, proved by recursion on `serial` so
`ExeBindings.canInhabitSiProp.holds` remains definitionally `env.canInhabit ctx serial`. -/
private theorem canInhabitClosed {ctx serial} {env : ExeBindings} {highStep lowStep}
    (holdsHigh : env.canInhabit ctx serial highStep) (stepBounded : lowStep ≤ highStep) :
    env.canInhabit ctx serial lowStep := by
  induction serial generalizing ctx with
  | zero =>
    cases ctx with
    | empty => trivial
    | set _ _ _ => exact False.elim holdsHigh
  | succ previousSerial ihPrevious =>
    cases ctx with
    | empty => exact False.elim holdsHigh
    | set previousCtx key entry =>
      obtain ⟨keyEq, serialEq, capturedEq, previousHolds, val, lookupEq, valHolds⟩ := holdsHigh
      exact ⟨keyEq, serialEq, capturedEq, ihPrevious previousHolds, val, lookupEq,
        (val.canInhabitSiProp ⟨_, entry.value, env⟩).closed valHolds stepBounded⟩

/-- `SiProp` wrapper around `ExeBindings.canInhabit`, witnessing downward closure of semantic context satisfaction in
the step index[^dot-iris].

[^dot-iris]: Corresponds to `env_oltyped` (`sG⟦ Γ ⟧* ρ`, `theories/iris_extra/lty.v`) and `G⟦ Γ ⟧ ρ`
(`theories/Dot/lr/unary_lr.v`) in `Blaisorblade/dot-iris` v1.0. -/
def canInhabitSiProp (ctx : CompilerCtx) (serial : Nat) (env : ExeBindings) : SiProp where
  holds := env.canInhabit ctx serial
  closed := canInhabitClosed

end Lp2lc.Active.SysDDiamond.ExeBindings
