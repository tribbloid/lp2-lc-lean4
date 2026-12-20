import Iris.BI.SIProp

import «Lp2lc».Active.SysDDiamond.Soundness.Eval

namespace Lp2lc.Active.SysDDiamond

open Iris Iris.BI Util

local stepindex Nat

/-- Each application splits the fuel budget between function, argument and body. -/
def safe (post : ExeVal → SiProp) (run : RecOpt ExeVal) : SiProp where
  holds step := ∀ fuel : Nat, 3 ^ fuel ≤ step →
    match run fuel with
    | .outOfFuel => True
    | .yield none => False
    | .yield (some val) => (post val).holds (step - 3 ^ fuel)
  closed := by sorry

private def atNext (step : Nat) (body : (nextStep : Nat) → nextStep < step → SiProp) : SiProp :=
  match step with
  | 0 => iprop(True)
  | nextStep + 1 => body nextStep (Nat.lt_succ_self nextStep)

/-- Interpret a type up to step index `step`. Stored types and function bodies restart at
strictly smaller indices in the environment captured by their definition. -/
private def semValUpTo (step : Nat) (env : ExeBindings) (typ : Typ serial) (val : ExeVal) : SiProp :=
  match typ with
  | .TTop => iprop(True)
  | .TBot => iprop(False)
  | .TAnd left right => iprop(semValUpTo step env left val ∧ semValUpTo step env right val)
  | .TOr left right => iprop(semValUpTo step env left val ∨ semValUpTo step env right val)
  | .TLit =>
    match val.value with
    | .lit _ => iprop(True)
    | _ => iprop(False)
  | .TFn input output =>
    match val.value with
    | .fn _ _ _
    | .fnPrimitive _ _ =>
      atNext step (λ nextStep _ => iprop(∀ argVal, semValUpTo step env input argVal →
        safe (semValUpTo nextStep (env.set (serial + 1) argVal) (output.apply .only))
          (applyVal val argVal)))
    | _ => iprop(False)
  | .TOnlyMember lower upper =>
    match val.value with
    | .onlyTypeDef memberTyp =>
      atNext step (λ nextStep _ =>
        let exact := semValUpTo nextStep val.captured memberTyp
        iprop(▷ ∀ elemVal, (semValUpTo nextStep env lower elemVal → exact elemVal) ∧
          (exact elemVal → semValUpTo nextStep env upper elemVal)))
    | _ => iprop(False)
  | .TOnlySelection path =>
    match evalPure env path with
    | some ⟨_, .onlyTypeDef memberTyp, captured⟩ =>
      atNext step (λ nextStep _ => iprop(▷ (semValUpTo nextStep captured memberTyp val)))
    | _ => iprop(False)
  | .TLater inner => atNext step (λ nextStep _ => iprop(▷ (semValUpTo nextStep env inner val)))

def semVal (env : ExeBindings) (typ : Typ serial) (val : ExeVal) : SiProp where
  holds step := (semValUpTo step env typ val).holds step
  closed := by sorry

end Lp2lc.Active.SysDDiamond
