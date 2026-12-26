import Iris.BI.SIProp

import «Lp2lc».Active.SysDDiamond.Soundness.SemType

open Iris Iris.BI

local stepindex Nat

namespace Lp2lc.Active.Util.RecOpt

/-- `SiProp` wrapper around `RecOpt.isSafe`, witnessing downward closure of operational safety in the step
index[^dot-iris].

[^dot-iris]: Corresponds to weakest precondition `wp` (`WP e {{ Φ }}`, `theories/pure_program_logic/weakestpre.v`) and
`interp_expr` (`sE⟦ τ ⟧`, `theories/iris_extra/lty.v`) in `Blaisorblade/dot-iris` v1.0. -/
def isSafeSiProp (run : RecOpt SysDDiamond.ExeVal) (post : SysDDiamond.ExeVal → SiProp) : SiProp where
  holds := run.isSafe (λ val => (post val).holds)
  closed := by
    intro highStep lowStep holdsHigh stepBounded fuel budgetBounded
    have holdsFuel := holdsHigh fuel (Nat.le_trans budgetBounded stepBounded)
    revert holdsFuel
    cases run fuel with
    | outOfFuel => exact id
    | yield outcome =>
      cases outcome with
      | none => exact id
      | some resultValue =>
        exact λ postHolds => (post resultValue).closed postHolds (Nat.sub_le_sub_right stepBounded (3 ^ fuel))

end Lp2lc.Active.Util.RecOpt

namespace Lp2lc.Active.SysDDiamond.ExeVal

/-- Downward closure of `ExeVal.canInhabit` in the step index, proved by structural recursion on `typValue` so
`ExeVal.canInhabitSiProp.holds` remains definitionally `val.canInhabit typ`. -/
private theorem canInhabitClosed {serial} {typValue : Typ serial} {env} {val : ExeVal} {highStep lowStep}
    (holdsHigh : val.canInhabit ⟨typValue, env⟩ highStep) (stepBounded : lowStep ≤ highStep) :
    val.canInhabit ⟨typValue, env⟩ lowStep := by
  cases typValue with
  | TTop =>
    unfold ExeVal.canInhabit
    trivial
  | TBot =>
    unfold ExeVal.canInhabit at holdsHigh
    exact False.elim holdsHigh
  | TAnd left right =>
    unfold ExeVal.canInhabit at holdsHigh ⊢
    exact ⟨canInhabitClosed holdsHigh.1 stepBounded, canInhabitClosed holdsHigh.2 stepBounded⟩
  | TOr left right =>
    unfold ExeVal.canInhabit at holdsHigh ⊢
    exact holdsHigh.imp (λ leftHolds => canInhabitClosed leftHolds stepBounded)
      (λ rightHolds => canInhabitClosed rightHolds stepBounded)
  | TLit =>
    unfold ExeVal.canInhabit at holdsHigh ⊢
    exact holdsHigh
  | TFn input output =>
    unfold ExeVal.canInhabit at holdsHigh ⊢
    revert holdsHigh
    cases val.value <;> first
      | exact λ fnHolds argVal subStep subStepBounded =>
          fnHolds argVal subStep (Nat.le_trans subStepBounded stepBounded)
      | exact id
  | TOnlyMember lower upper =>
    unfold ExeVal.canInhabit at holdsHigh ⊢
    revert holdsHigh
    cases val.value <;> first
      | exact λ memberHolds elemVal subStep subStepStrict =>
          memberHolds elemVal subStep (Nat.lt_of_lt_of_le subStepStrict stepBounded)
      | exact id
  | TOnlySelection path =>
    unfold ExeVal.canInhabit at holdsHigh ⊢
    revert holdsHigh
    cases Pure.evaluate path env with
    | none => exact id
    | some memberVal =>
      cases memberVal with
      | mk _ memberInner _ =>
        cases memberInner <;> first
          | exact λ selectionHolds nextStep nextStepStrict =>
              selectionHolds nextStep (Nat.lt_of_lt_of_le nextStepStrict stepBounded)
          | exact id
  | TSingleton path =>
    unfold ExeVal.canInhabit at holdsHigh ⊢
    exact holdsHigh
  | TLater inner =>
    unfold ExeVal.canInhabit at holdsHigh ⊢
    exact λ nextStep nextStepStrict => holdsHigh nextStep (Nat.lt_of_lt_of_le nextStepStrict stepBounded)

/-- `SiProp` wrapper around `ExeVal.canInhabit`, witnessing downward closure of semantic type membership in the step
index[^dot-iris].

[^dot-iris]: Corresponds to `pty_interp` (`V⟦ T ⟧`) in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/lr/dot_lty.v`,
`theories/Dot/lr/unary_lr.v`). -/
def canInhabitSiProp {serial} (typ : ExeTyp serial) (val : ExeVal) : SiProp where
  holds := val.canInhabit typ
  closed := canInhabitClosed

end Lp2lc.Active.SysDDiamond.ExeVal
