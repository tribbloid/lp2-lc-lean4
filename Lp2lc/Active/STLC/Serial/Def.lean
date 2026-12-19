import «Lp2lc».Active.STLC.STLCDef
import «Lp2lc».Active.NatBindings

namespace Lp2lc.Active.STLC

open Lp2lc.Active.Util

---------------------------- Concrete indexed AST ----------------------------

abbrev AST (serial : Nat := 0) (label : Label) := -- TODO: the label argument is just currying
  Pre.AST { B := String, I := IndexEncoding.Serial, index := ⟨serial⟩ } label

abbrev Binder (serial : Nat := 0) (label : Label) :=
  Pre.Binder { B := String, I := IndexEncoding.Serial, index := ⟨serial⟩ } label

abbrev Val (serial : Nat := 0) := AST serial .val
abbrev Pure (serial : Nat := 0) := AST serial .pure
abbrev Trm (serial : Nat := 0) := AST serial .trm
abbrev Typ (serial : Nat := 0) := AST serial .typ

namespace Val

def asTrm {serial} (self : Val serial) : Trm serial := .pure (.val self)

instance {serial} : Coe (Val serial) (Trm serial) := ⟨asTrm⟩

end Val

-- set_option genSizeOf false in
/-- A source value together with the bindings captured when it was evaluated. -/
abbrev ExeVal := Closure (Val ·)

abbrev ExeBindings := NatBindings ExeVal -- append-only

end STLC
