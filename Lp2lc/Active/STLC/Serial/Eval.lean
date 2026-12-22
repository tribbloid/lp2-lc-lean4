import «Lp2lc».Active.STLC.Serial.Infer

namespace Lp2lc.Active.STLC
open Lp2lc.Active.Util

namespace AST

/-- Evaluate using the caller's bindings, preserving rejection separately from runtime corruption.
Every recursive resolution consumes one unit of fuel. -/
def eval {n} (self : Trm n) (bindings : ExeBindings := .empty) : RecOpt (Return ExeVal) := λ fuel =>
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    letI : DecidableEq (Option Typ) := Option.instDecidableEq (inst := typDecidableLE)
    match self with
    | .pure (.val value) => .yield (some (.some (.mk n value bindings)))
    | .pure (.ref _ under) => .yield ((bindings under.sourceIndex.down).map .some)
    | .apply fn arg =>
      match eval fn bindings fuel, eval arg bindings fuel with
      | .yield (some (.some (.mk context (.fn tIn body) captured))), .yield (some (.some value)) =>
        (infer value.value.asTrm value.captured fuel).flatMap (λ result =>
          if result = some (resolveType tIn) then
            eval (body.apply .only) (captured.set (context + 1) value) fuel
          else .yield none)
      | .yield (some (.some (.mk context (.fnPrimitive tOut op) captured))),
          .yield (some (.some (.mk _ (.lit repr) _))) =>
        let value := op repr
        (infer (.pure (.val value)) captured fuel).map (λ result =>
          some (if result = some (resolveType tOut) then .some ⟨context, value, captured⟩
            else .corrupted .malformedFnPrimitive))
      | .yield (some (.corrupted reason)), .yield (some _)
      | .yield (some _), .yield (some (.corrupted reason)) => .yield (some (.corrupted reason))
      | .yield _, .yield _ => .yield none
      | _, _ => .outOfFuel

namespace Fundamental

def safety {n} (trm : Trm n) (bindings : ExeBindings) (typ : Typ) : Prop :=
  (trm.eval bindings).isSemiDecidable (λ result => result.isSafe (λ value =>
    (value.value.asTrm.infer value.captured).isDecidable (λ inferred => inferred = typ)))

end Fundamental

namespace Conjecture

/-- Evaluation that succeeds with smaller fuel succeeds with the same value at larger fuel. -/
def termEvalMonotone : Prop :=
  ∀ {n} (trm : Trm n) (bindings : ExeBindings),
    (eval trm bindings).Monotone

/-- Successful inference excludes evaluation rejection and preserves the inferred type of every result. -/
def inferEvalSafety : Prop :=
  ∀ {n} (trm : Trm n) (bindings : ExeBindings) (inferFuel : Nat) (typ : Typ),
    infer trm bindings inferFuel = .yield (some typ) →
      (eval trm bindings).isSemiDecidable (λ result => result.isSafe (λ value =>
        ∃ valueFuel,
          infer value.value.asTrm value.captured valueFuel = .yield (some typ)))

/-- A successfully inferred type makes the executable term safe at that type. -/
def fundamentalMain : Prop :=
  ∀ {n} (trm : Trm n) (bindings : ExeBindings) (fuel : Nat) (typ : Typ),
    trm.infer bindings fuel = .yield (some typ) → Fundamental.safety trm bindings typ

/--
If compilation succeeds, the term must be safe.

TODO: this is the "Paranoid Fundamental theorem": compilation may fail even when term evaluation succeeds.
-/
def fundamentalParanoid : Prop :=
  ∀ {n} (trm : Trm n) (bindings : ExeBindings),
    (trm.infer bindings).ifSucceedMustSatisfy (Fundamental.safety trm bindings)

end Conjecture

end AST

end Lp2lc.Active.STLC
