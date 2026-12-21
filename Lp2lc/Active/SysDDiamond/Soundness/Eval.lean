import «Lp2lc».Active.SysDDiamond.Serial.Def

namespace Lp2lc.Active.SysDDiamond

open Util

/-- Evaluates a stable pure expression in zero steps by closing a value with `env` or looking up a lexical reference. -/
def Pure.evaluate {serial} (path : Pure serial) (env : ExeBindings) : Option ExeVal :=
  match path with
  | .val val => some ⟨serial, val, env⟩
  | .ref _ under => env under.sourceIndex.down

mutual

/-- Evaluates a term under `env` with fuel bounding each recursive branch independently rather than counting total
linear steps. -/
def Trm.evaluate {serial} (term : Trm serial) (env : ExeBindings) : RecOpt ExeVal := λ fuel =>
  match fuel with
  | 0 => .outOfFuel
  | rest + 1 =>
    match term with
    | .pure path => .yield (Pure.evaluate path env)
    | .skip inner => Trm.evaluate inner env rest
    | .apply fn arg =>
      let proceed (subterm : Trm serial) (next : ExeVal → Rec.Outcome (Option ExeVal)) :=
        (subterm.evaluate env rest).flatMap (λ result => result.elim (.yield none) next)
      proceed fn (λ fnVal => proceed arg (λ argVal => fnVal.apply argVal rest))

/-- Invokes a closure or primitive value on `argVal` using the caller's remaining fuel for its body. -/
def ExeVal.apply (fnVal argVal : ExeVal) : RecOpt ExeVal := λ fuel =>
  match fnVal.value, argVal.value with
  | .fn _ _ body, _ => Trm.evaluate (body.apply .only) (fnVal.captured.set (fnVal.serial + 1) argVal) fuel
  | .fnPrimitive _ op, .lit repr => .yield (some ⟨fnVal.serial, op repr, fnVal.captured⟩)
  | _, _ => .yield none

end

end Lp2lc.Active.SysDDiamond
