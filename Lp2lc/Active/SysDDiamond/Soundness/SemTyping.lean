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

variable {Γ} {S T U A B F G R : Typ n} {out : Binder n .typ} {p : Pure n} {e a : Trm n}

theorem semSub_refl : SemSub Γ T T := by sorry

theorem semSub_trans (h₁ : SemSub Γ S T) (h₂ : SemSub Γ T U) : SemSub Γ S U := by sorry

theorem semSub_top : SemSub Γ T .TTop := by sorry

theorem semSub_bot : SemSub Γ .TBot T := by sorry

theorem semSub_and_left : SemSub Γ (.TAnd S T) S := by sorry

theorem semSub_and_right : SemSub Γ (.TAnd S T) T := by sorry

theorem semSub_and_intro (h₁ : SemSub Γ S T) (h₂ : SemSub Γ S U) :
    SemSub Γ S (.TAnd T U) := by sorry

theorem semSub_or_left : SemSub Γ S (.TOr S T) := by sorry

theorem semSub_or_right : SemSub Γ T (.TOr S T) := by sorry

theorem semSub_or_elim (h₁ : SemSub Γ S U) (h₂ : SemSub Γ T U) :
    SemSub Γ (.TOr S T) U := by sorry

theorem semSub_and_member_tighten {L₁ L₂ U₁ U₂ : Typ n} :
    SemSub Γ (.TAnd (.TOnlyMember L₁ U₁) (.TOnlyMember L₂ U₂))
      (.TOnlyMember (.TOr L₁ L₂) (.TAnd U₁ U₂)) := by sorry

theorem semSub_member (lo : SemSub Γ T S) (hi : SemSub Γ A B) :
    SemSub Γ (.TOnlyMember S A) (.TOnlyMember T B) := by sorry

theorem semSub_fn {other : Binder n .typ} (domain : SemSub Γ T S)
    (codomain : SemSub (Γ.extend T) (out.apply .only) (other.apply .only)) :
    SemSub Γ (.TFn S out) (.TFn T other) := by sorry

/-- Check the dependent output separately on each input branch. -/
theorem semSub_fn_and_supertype {left right : Binder n .typ}
    (h₁ : SemSub (Γ.extend A) (out.apply .only) (left.apply .only))
    (h₂ : SemSub (Γ.extend B) (out.apply .only) (right.apply .only)) :
    SemSub Γ (.TFn (.TOr A B) out) (.TAnd (.TFn A left) (.TFn B right)) := by sorry

theorem compat_sel_lower (h : SemPure Γ p (.TOnlyMember S U)) :
    SemSub Γ S (.TOnlySelection p) := by sorry

theorem compat_sel_upper (h : SemPure Γ p (.TOnlyMember S U)) :
    SemSub Γ (.TOnlySelection p) (.TLater U) := by sorry

theorem compat_sub (h : SemTyped Γ e S) (sub : SemSub Γ S T) : SemTyped Γ e T := by sorry

theorem compat_var (h : Γ.HasVar p T) : SemPure Γ p T := by sorry

theorem compat_pure_sub (h : SemPure Γ p S) (sub : SemSub Γ S T) : SemPure Γ p T := by sorry

theorem compat_pure (h : SemPure Γ p T) : SemTyped Γ (.pure p) T := by sorry

theorem compat_lit (b : String) : SemPure (n := n) Γ (.val (.lit b)) .TLit := by sorry

theorem compat_fn {body : Binder n .trm}
    (h : SemTyped (Γ.extend S) (body.apply .only) (out.apply .only)) :
    SemPure Γ (.val (.fn S body)) (.TFn S out) := by sorry

theorem compat_fnPrimitive {op : String → Val n} (h : PrimitiveSound Γ out op) :
    SemPure Γ (.val (.fnPrimitive out op)) (.TFn .TLit out) := by sorry

theorem compat_onlyTypeDef : SemPure Γ (.val (.onlyTypeDef T)) (.TOnlyMember T T) := by sorry

theorem compat_skip (h : SemTyped Γ e (.TLater T)) : SemTyped Γ (.skip e) T := by sorry

theorem compat_apply (h : SemPure Γ p S) (inst : Instantiates out p R) :
    SemCall Γ (.TFn S out) (.pure p) R := by sorry

/-- Widen under the actual argument type, reversing the order in negative positions. -/
theorem compat_apply_avoid {wide : Typ (n + 1)} (arg : SemTyped Γ a A) (domain : SemSub Γ A S)
    (avoid : SemSub (Γ.extend A) (out.apply .only) wide) (fresh : Weakens R wide) :
    SemCall Γ (.TFn S out) a R := by sorry

/-- Project a single applicable intersection branch, including inside a union. -/
theorem compat_call_sub (sub : SemSub Γ F G) (call : SemCall Γ G a R) : SemCall Γ F a R := by sorry

theorem compat_apply_and (left : SemCall Γ F a S) (right : SemCall Γ G a T) :
    SemCall Γ (.TAnd F G) a (.TAnd S T) := by sorry

theorem compat_apply_or (left : SemCall Γ F a S) (right : SemCall Γ G a T) :
    SemCall Γ (.TOr F G) a (.TOr S T) := by sorry

theorem compat_call (fn : SemTyped Γ e F) (call : SemCall Γ F a R) :
    SemTyped Γ (.apply e a) R := by sorry

variable {Φ : SemPred} {ρ : ExeBindings}

theorem evalSafe_adequacy (h : ⊢ EvalSafe Φ ρ e) (fuel : Nat) :
    eval ρ e fuel ≠ .yield none := by sorry

theorem evalSafe_adequacy_val {v : ExeVal} (h : ⊢ EvalSafe Φ ρ e) {fuel : Nat}
    (hok : eval ρ e fuel = .yield (some v)) (j : Nat) : (Φ v).holds j := by sorry

end Lp2lc.Active.SysDDiamond
