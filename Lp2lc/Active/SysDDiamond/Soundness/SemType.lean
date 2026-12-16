import Iris.BI.SIProp

import «Lp2lc».Active.SysDDiamond.Soundness.Eval

namespace Lp2lc.Active.SysDDiamond

open Iris Iris.BI Util

local stepindex Nat

abbrev SemPred := ExeVal → SiProp

/-- Each application splits the depth budget between function, argument and body. -/
def safe (Φ : SemPred) (run : RecOpt ExeVal) : SiProp where
  holds j := ∀ k : Nat, 3 ^ k ≤ j →
    match run k with
    | .outOfFuel => True
    | .yield none => False
    | .yield (some v) => (Φ v).holds (j - 3 ^ k)
  closed := by sorry

def EvalSafe {n} (Φ : SemPred) (ρ : ExeBindings) (e : Trm n) : SiProp :=
  safe Φ (eval ρ e)

/-- Expose the universe hidden by UAST to Iris's pointwise COFE instance. -/
private abbrev TypDomain (n : Nat) : Type 2 := Typ n

abbrev SemValFn := {n : Nat} → ExeBindings → TypDomain n → SemPred

def SemPred.sub (S T : SemPred) : SiProp := iprop(∀ v, S v → T v)

@[match_pattern] private abbrev bind := @Pre.Binder.mk

/-- Follow syntax structurally through binders. Only a stored type restarts interpretation,
under a guard and in the environment captured by its definition. -/
def semValF (rec : SemValFn) : SemValFn := λ ρ T =>
  let rec visit {P l} (node : Pre.AST P l) {m : Nat}
      (serial : P = { B := String, I := .Serial, index := ⟨m⟩ }) (env : ExeBindings)
      (v : ExeVal) : SiProp :=
    match node with
    | .TTop => iprop(True)
    | .TBot => iprop(False)
    | .TAnd S T => iprop(visit S serial env v ∧ visit T serial env v)
    | .TOr S T => iprop(visit S serial env v ∨ visit T serial env v)
    | .TLit =>
      match v.value with
      | .lit _ => iprop(True)
      | _ => iprop(False)
    | .TFn input (bind output) =>
      match v.value with
      | .fn _ _
      | .fnPrimitive _ _ =>
        let next := congrArg Parameters.Next serial
        let result := output ((congrArg Parameters.TRef next).mpr .only)
        let post (a : ExeVal) := visit result (m := m + 1) next (env.set (m + 1) a)
        iprop(∀ a, visit input serial env a → safe (post a) (applyVal v a))
      | _ => iprop(False)
    | .TOnlyMember lower upper =>
      match v.value with
      | .onlyTypeDef S =>
        let exact := rec v.captured S
        iprop(▷ (SemPred.sub (visit lower serial env) exact) ∧
          ▷ (SemPred.sub exact (visit upper serial env)))
      | _ => iprop(False)
    | .TOnlySelection p =>
      let path : Pure m := (congrArg (λ Q => Pre.AST Q .pure) serial).mp p
      match evalPure env path with
      | some ⟨_, .onlyTypeDef S, captured⟩ => iprop(▷ (rec captured S v))
      | _ => iprop(False)
    | .TLater U => iprop(▷ (visit U serial env v))
    | _ => iprop(False)
  termination_by structural node
  visit T rfl ρ

instance semValF_contractive : OFE.Contractive semValF := by sorry

def semVal : SemValFn := Iris.fixpoint (α := SemValFn) semValF

theorem semVal_unfold : Eq (α := SemValFn) semVal (semValF semVal) := by sorry

variable {n} (ρ : ExeBindings)

def SemSubEnv (S T : Typ n) : SiProp := SemPred.sub (semVal ρ S) (semVal ρ T)

theorem semVal_badBounds_uninhabited (v : ExeVal) :
    semVal (n := n) ρ (.TOnlyMember .TTop .TBot) v ⊢ ▷ False := by sorry

end Lp2lc.Active.SysDDiamond
