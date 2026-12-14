import «Lp2lc».Active.SysDDiamond.Serial.Def

namespace Lp2lc.Active.SysDDiamond

inductive EvalResult (α : Type 2) where
  | timeout
  | error
  | ok (val : α)

variable {n}

def evalPure (ρ : ExeBindings) (p : Pure n) : EvalResult ExeVal :=
  match p with
  | .val v => .ok ⟨n, v, ρ⟩
  | .ref _ under =>
    match ρ under.sourceIndex.down with
    | some v => .ok v
    | none => .error

/-- Invoke a closure using the caller's remaining depth for its body. -/
def applyVal (run : ∀ {m}, ExeBindings → Trm m → EvalResult ExeVal)
    (vf va : ExeVal) : EvalResult ExeVal :=
  match vf.value, va.value with
  | .fn _ body, _ => run (vf.captured.set (vf.n + 1) va) (body.apply .only)
  | .fnPrimitive _ op, .lit b => .ok ⟨vf.n, op b, vf.captured⟩
  | _, _ => .error

private def EvalResult.bind (self : EvalResult ExeVal) (next : ExeVal → EvalResult ExeVal) :
    EvalResult ExeVal :=
  match self with
  | .timeout => .timeout
  | .error => .error
  | .ok v => next v

/-- Call by value with tree-depth fuel. Sibling computations get the same budget. -/
def eval (fuel : Nat) {n} (ρ : ExeBindings) (e : Trm n) : EvalResult ExeVal :=
  match fuel with
  | 0 => .timeout
  | k + 1 =>
    match e with
    | .pure p => evalPure ρ p
    | .skip term => eval k ρ term
    | .apply fn arg =>
      (eval k ρ fn).bind (λ vf => (eval k ρ arg).bind (applyVal (eval k) vf))

theorem eval_fuel_mono {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) {ρ : ExeBindings} {e : Trm n} {v : ExeVal}
    (hok : eval k₁ ρ e = .ok v) : eval k₂ ρ e = .ok v := by sorry

end Lp2lc.Active.SysDDiamond
