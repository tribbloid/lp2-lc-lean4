import «Lp2lc».Active.Shared

namespace Lp2lc.Active.Util

/-- Finite source-index bindings, newest entry first. -/
inductive NatBindings (α : Type 2) where
  | empty
  | set (self : NatBindings α) (index : Nat) (value : α)

namespace NatBindings

variable {α : Type 2}

def get (self : NatBindings α) (index : Nat) : Option α :=
  match self with
  | .empty => none
  | .set bindings key value => if key = index then some value else bindings.get index

def without (self : NatBindings α) (target : Nat) : NatBindings α :=
  match self with
  | .empty => .empty
  | .set previous index entry =>
    let previous := previous.without target
    if index == target then previous else previous.set index entry

instance : CoeFun (NatBindings α) (λ _ => Nat → Option α) := ⟨get⟩

end NatBindings

end Util
