import «Lp2lc».Active.SysDDiamond.Serial.Def

namespace Lp2lc.Active.SysDDiamond

open Util

def evalPure {serial} (env : ExeBindings) (path : Pure serial) : Option ExeVal :=
  match path with
  | .val val => some ⟨serial, val, env⟩
  | .ref _ under => env under.sourceIndex.down

mutual

/-- Fuel bounds each recursive branch independently rather than counting total linear steps. -/
def eval {serial} (env : ExeBindings) (term : Trm serial) : RecOpt ExeVal := λ fuel =>
  match fuel with
  | 0 => .outOfFuel
  | rest + 1 =>
    match term with
    | .pure path => .yield (evalPure env path)
    | .skip inner => eval env inner rest
    | .apply fn arg =>
      let proceed (subterm : Trm serial) (next : ExeVal → Rec.Outcome (Option ExeVal)) :=
        (eval env subterm rest).flatMap (λ result => result.elim (.yield none) next)
      proceed fn (λ fnVal => proceed arg (λ argVal => applyVal fnVal argVal rest))

/-- Invoke a closure using the caller's remaining fuel for its body. -/
def applyVal (fnVal argVal : ExeVal) : RecOpt ExeVal := λ fuel =>
  match fnVal.value, argVal.value with
  | .fn _ _ body, _ => eval (fnVal.captured.set (fnVal.serial + 1) argVal) (body.apply .only) fuel
  | .fnPrimitive _ op, .lit repr => .yield (some ⟨fnVal.serial, op repr, fnVal.captured⟩)
  | _, _ => .yield none

end

end Lp2lc.Active.SysDDiamond
