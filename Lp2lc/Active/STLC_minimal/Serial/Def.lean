import «Lp2lc».Active.STLC_minimal.STLCDef
import «Lp2lc».Active.NatBindings

namespace Lp2lc.Active.STLC_minimal

open Lp2lc.Active.Util

abbrev AST (serial : Nat := 0) (label : Label) :=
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

abbrev ExeVal := Closure (Val ·)

abbrev ExeBindings := NatBindings ExeVal

end STLC_minimal
