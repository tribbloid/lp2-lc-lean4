import «Lp2lc».Active.SysDDiamond.Serial.Def

namespace Lp2lc.Active.SysDDiamond

open Util

def evalPure {depth} (env : ExeBindings) (path : Pure depth) : Option ExeVal :=
  match path with
  | .val val => some ⟨depth, val, env⟩
  | .ref _ under => env under.sourceIndex.down

mutual

/-- Tree-depth fuel bounds each branch. -/
def eval {depth} (env : ExeBindings) (term : Trm depth) : RecOpt ExeVal := λ fuel =>
  match fuel with
  | 0 => .outOfFuel
  | rest + 1 =>
    match term with
    | .pure path => .yield (evalPure env path)
    | .skip inner => eval env inner rest
    | .apply fn arg =>
      let proceed (subterm : Trm depth) (next : ExeVal → Rec.Outcome (Option ExeVal)) :=
        (eval env subterm rest).flatMap (λ result => result.elim (.yield none) next)
      proceed fn (λ fnVal => proceed arg (λ argVal => applyVal fnVal argVal rest))

/-- Invoke a closure using the caller's remaining depth for its body. -/
def applyVal (fnVal argVal : ExeVal) : RecOpt ExeVal := λ fuel =>
  match fnVal.value, argVal.value with
  | .fn _ _ body, _ => eval (fnVal.captured.set (fnVal.n + 1) argVal) (body.apply .only) fuel
  | .fnPrimitive _ op, .lit repr => .yield (some ⟨fnVal.n, op repr, fnVal.captured⟩)
  | _, _ => .yield none

end

end Lp2lc.Active.SysDDiamond
