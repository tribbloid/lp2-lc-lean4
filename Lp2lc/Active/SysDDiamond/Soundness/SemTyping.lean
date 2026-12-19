import «Lp2lc».Active.SysDDiamond.Soundness.SemType

namespace Lp2lc.Active.SysDDiamond

/-- Re-express an earlier annotation in a deeper serial scope without changing its meaning. -/
def Weakens {m n} (S : Typ m) (T : Typ n) : Prop := m ≤ n ∧ ∀ ρ, semVal ρ S = semVal ρ T

/-- Each annotation captures exactly the preceding context. Its free references are
realized by the corresponding earlier slots of the runtime environment. -/
def semCtx (depth : Nat) (Γ : Ctx) (ρ : ExeBindings) (j : Nat) : Prop :=
  match depth, Γ with
  | 0, .empty => True
  | i + 1, .set prev key entry =>
    (key = i + 1 ∧ entry.n = i ∧ entry.captured = prev) ∧
      semCtx i prev ρ j ∧ ∃ v, ρ key = some v ∧ semVal ρ entry.value j v
  | _, _ => False

def Ctx.HasVar {n} (Γ : Ctx) (p : Pure n) (T : Typ n) : Prop :=
  match p with
  | .ref _ under => ∃ entry, Γ under.sourceIndex.down = some entry ∧ Weakens entry.value T
  | .val _ => False

/-- Substitute a stable argument by interpreting the opened output in the extended environment. -/
def Instantiates {n} (out : Binded n .typ) (p : Pure n) (R : Typ n) : Prop :=
  ∀ ρ a, evalPure ρ p = some a → semVal (ρ.set (n + 1) a) (out.apply .only) = semVal ρ R

section
variable {n} (Γ : Ctx)

def SemSub (S T : Typ n) : Prop := ∀ ρ j, semCtx n Γ ρ j → ∀ v, semVal ρ S j v → semVal ρ T j v

def SemTyped (e : Trm n) (T : Typ n) : Prop :=
  ∀ ρ j, semCtx n Γ ρ j → safe (semVal ρ T) (eval ρ e) j

/-- A primitive sees the literal payload, while its result annotation sees the whole argument. -/
def PrimitiveSound (out : Binded n .typ) (op : String → Val n) : Prop :=
  ∀ ρ j i captured b, semCtx n Γ ρ j →
    semVal (ρ.set (n + 1) ⟨i, .lit b, captured⟩) (out.apply .only) j ⟨n, op b, ρ⟩

end

end Lp2lc.Active.SysDDiamond
