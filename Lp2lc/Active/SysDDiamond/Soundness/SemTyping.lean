import «Lp2lc».Active.SysDDiamond.Soundness.SemType

namespace Lp2lc.Active.SysDDiamond

open Iris Iris.BI Util

local stepindex Nat

variable {n m}

/-- Re-express an earlier annotation in a deeper serial scope without changing its meaning. -/
def Weakens (S : Typ m) (T : Typ n) : Prop := m ≤ n ∧ ∀ ρ, semVal ρ S = semVal ρ T

def Ctx.Binds (Γ : Ctx) (index : Nat) (T : Typ m) : Prop :=
  ∃ entry, Γ index = some entry ∧ Weakens entry.value T

/-- Each annotation captures exactly the preceding context. Its free references are
realized by the corresponding earlier slots of the runtime environment. -/
def semCtx (depth : Nat) (Γ : Ctx) (ρ : ExeBindings) : SiProp :=
  match depth, Γ with
  | 0, .empty => iprop(True)
  | i + 1, .set prev key entry =>
    iprop(⌜key = i + 1 ∧ entry.n = i ∧ entry.captured = prev⌝ ∧
      semCtx i prev ρ ∧ ∃ v, ⌜ρ key = some v⌝ ∧ semVal ρ entry.value v)
  | _, _ => iprop(False)

def Ctx.HasVar (Γ : Ctx) (p : Pure n) (T : Typ n) : Prop :=
  match p with
  | .ref _ under => Γ.Binds under.sourceIndex.down T
  | .val _ => False

variable (Γ : Ctx)

def SemSub (S T : Typ n) : Prop := ∀ ρ, semCtx n Γ ρ ⊢ SemSubEnv ρ S T

/-- Stable paths must resolve even at index zero, where EvalSafe alone is vacuous. -/
def SemPure (p : Pure n) (T : Typ n) : Prop :=
  ∀ ρ, semCtx n Γ ρ ⊢ ∃ v, ⌜evalPure ρ p = some v⌝ ∧ semVal ρ T v

def SemTyped (e : Trm n) (T : Typ n) : Prop :=
  ∀ ρ, semCtx n Γ ρ ⊢ EvalSafe (semVal ρ T) ρ e

/-- A call-site judgment shares the argument across all matching overloads. -/
def SemCall (F : Typ n) (arg : Trm n) (R : Typ n) : Prop :=
  ∀ ρ, semCtx n Γ ρ ⊢ EvalSafe (λ a =>
    iprop(∀ f, semVal ρ F f → safe (semVal ρ R) (applyVal f a))) ρ arg

/-- Substitute a stable argument by interpreting the opened output in the extended environment. -/
def Instantiates (out : Binder n .typ) (p : Pure n) (R : Typ n) : Prop :=
  ∀ ρ a, evalPure ρ p = some a → semVal (ρ.set (n + 1) a) (out.apply .only) = semVal ρ R

/-- A primitive sees the literal payload, while its result annotation sees the whole argument. -/
def PrimitiveSound (out : Binder n .typ) (op : String → Val n) : Prop :=
  ∀ ρ i captured b, semCtx n Γ ρ ⊢
    semVal (ρ.set (n + 1) ⟨i, .lit b, captured⟩) (out.apply .only) ⟨n, op b, ρ⟩


end Lp2lc.Active.SysDDiamond
