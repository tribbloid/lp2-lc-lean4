import «Lp2lc».Active.DTLC.DTLCDef
import «Lp2lc».Active.NatBindings

namespace Lp2lc.Active.DTLC

open Lp2lc.Active.Util

---------------------------- Concrete indexed AST ----------------------------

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

end Val

/-- A source value together with its captured runtime bindings. -/
abbrev ExeVal := Closure (Val ·)

abbrev ExeBindings := NatBindings ExeVal

end DTLC
