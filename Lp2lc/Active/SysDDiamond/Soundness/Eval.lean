import «Lp2lc».Active.SysDDiamond.Serial.Def

namespace Lp2lc.Active.SysDDiamond

open Util

def evalPure {n} (ρ : ExeBindings) (p : Pure n) : Option ExeVal :=
  match p with
  | .val v => some ⟨n, v, ρ⟩
  | .ref _ under => ρ under.sourceIndex.down

mutual

/-- Tree-depth fuel bounds each branch. A yielded `none` means execution got stuck. -/
def eval {n} (ρ : ExeBindings) (e : Trm n) : RecOpt ExeVal := λ fuel =>
  match fuel with
  | 0 => .outOfFuel
  | k + 1 =>
    match e with
    | .pure p => .yield (evalPure ρ p)
    | .skip term => eval ρ term k
    | .apply fn arg =>
      let proceed (t : Trm n) (next : ExeVal → Rec.Outcome (Option ExeVal)) :=
        (eval ρ t k).flatMap (λ result => result.elim (.yield none) next)
      proceed fn (λ vf => proceed arg (λ va => applyVal vf va k))

/-- Invoke a closure using the caller's remaining depth for its body. -/
def applyVal (vf va : ExeVal) : RecOpt ExeVal := λ fuel =>
  match vf.value, va.value with
  | .fn _ body, _ => eval (vf.captured.set (vf.n + 1) va) (body.apply .only) fuel
  | .fnPrimitive _ op, .lit b => .yield (some ⟨vf.n, op b, vf.captured⟩)
  | _, _ => .yield none

end

theorem eval_fuel_mono {n} (ρ : ExeBindings) (e : Trm n) : (eval ρ e).Monotone := by sorry

end Lp2lc.Active.SysDDiamond
