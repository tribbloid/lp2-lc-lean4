import «Lp2lc».Active.STLC.UId.Infer

namespace Lp2lc.Active.STLC
open Lp2lc.Active.Util

namespace Root.Trm

/-- Evaluates through shared value receipts and structurally substitutes the minted argument.

Type-only receipts are rejected. Every recursive call consumes predecessor fuel; the callback
receives only `.inr ()`, never the runtime receipt being substituted into its canonical body.
-/
def eval {refs : UIdRefs} [build : BuildEnv refs] (self : refs.base.Trm) : RecOpt (Return refs.base.Val)
  | 0 => .outOfFuel
  | fuel + 1 =>
    match self with
    | .pure (.val value) => .yield (some (.some value))
    | .apply fnTerm arg =>
      match eval fnTerm fuel, eval arg fuel with
      | .yield (some (.some (.fn _ body))), .yield (some (.some arg)) =>
        eval (Root.Binder.apply body (build.uid2val arg)) fuel
      | .yield (some (.some (.fnPrimitive tOut op))), .yield (some (.some (.lit repr))) =>
        let value := op repr
        letI : DecidableEq (Option refs.base.Typ) := Option.instDecidableEq (inst := typDecidableLE)
        (infer (.pure (.val value)) fuel).map (λ result =>
          some (if result = some tOut then .some value else .corrupted .malformedFnPrimitive))
      | .yield (some (.corrupted reason)), .yield (some _)
      | .yield (some _), .yield (some (.corrupted reason)) => .yield (some (.corrupted reason))
      | .yield _, .yield _ => .yield none
      | _, _ => .outOfFuel
    | .pure (.ref carrier under) => .yield ((refs.uid2both.get (mapRef under carrier)).getRight?.map .some)

namespace Conjecture

/-- Evaluation preserves every completed result, including rejection, when fuel increases. -/
def termEvalMonotone : Prop :=
  ∀ {refs : UIdRefs} [BuildEnv refs] (trm : refs.base.Trm), trm.eval.Monotone

end Conjecture

end Root.Trm

/-- Evaluation cannot reject; every returned value can be inferred at the claimed type. -/
def safety {refs : UIdRefs} [BuildEnv refs] (trm : refs.base.Trm) (typ : refs.base.Typ) : Prop :=
  trm.eval.isSemiDecidable (·.isSafe (λ value => value.asTrm.infer.isDecidable (· = typ)))

namespace Fundamental

/-- Successful runtime inference excludes evaluation rejection and preserves the result's type. -/
def main : Prop :=
  ∀ {refs : UIdRefs} [BuildEnv refs] (trm : refs.base.Trm) (fuel : Nat) (typ : refs.base.Typ),
    trm.infer fuel = .yield (some typ) → safety trm typ

end Fundamental

end Lp2lc.Active.STLC
