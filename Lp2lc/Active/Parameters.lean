import «Lp2lc».Active.Util

namespace Lp2lc.Active.Util

structure IndexEncoding : Type 2 where
  Index : Type 1
  getRefType (index : Index) : URef
  inc (index : Index) : Index -- TODO: for intrinsically typed AST binder this should be "Index -> Typ -> Index"

namespace IndexEncoding

/-- Naive PHOAS binding using an unknown type directly as input; `inc` does nothing. -/
abbrev Free : IndexEncoding := {Index := Type, getRefType := id, inc := λ T => T}

/-- Each binder adds a tagged `Unit` slot.

UId semantics opens only that contractible slot at `.inr ()` and substitutes receipts structurally.
The stored callback is internal syntax construction data; do not consume it as a nonuniform function.
-/
abbrev FreeOrUnit : IndexEncoding := {Index := Type, getRefType := id, inc := λ T => T ⊕ Unit}

/-- A proxy whose type records a lexical context slot. -/
inductive SerialProxy : Nat → URef where
| only {serial : Nat} : SerialProxy serial

/-- De Bruijn serial: index is fixed and incremental for every binder position-/
abbrev Serial : IndexEncoding := {
  Index := ULift.{1} Nat
  getRefType := λ t => SerialProxy t.down
  inc := λ t => ⟨t.down + 1⟩
}

end IndexEncoding

structure Parameters extends HasByteCode where
  I: IndexEncoding
  index: I.Index

namespace Parameters
section variable (this : Parameters)

abbrev Ref := this.I.getRefType this.index

abbrev Next := {this with index := this.I.inc this.index}

/-- A witness that a context is reachable by extending an earlier context. -/
inductive Under (base : Parameters) : Parameters → Type 2 where
| same : Under base base
| lower {p2} (prev : Under base p2) : Under base p2.Next

def Under.sourceIndex {base target} (self : Under base target) : target.I.Index :=
  match self with
  | .same => base.index
  | .lower prev => prev.sourceIndex

end

end Parameters

end Lp2lc.Active.Util
