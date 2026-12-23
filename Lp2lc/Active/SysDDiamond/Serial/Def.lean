import «Lp2lc».Active.SysDDiamond.DDiamondDef
import «Lp2lc».Active.NatBindings

namespace Lp2lc.Active.SysDDiamond

open Lp2lc.Active.Util

abbrev AST (serial : Nat := 0) (label : Label) :=
  Pre.AST { B := String, I := IndexEncoding.Serial, index := ⟨serial⟩ } label

abbrev Binded (serial : Nat := 0) (label : Label) :=
  Pre.Binded { B := String, I := IndexEncoding.Serial, index := ⟨serial⟩ } label

abbrev Val (serial : Nat := 0) := AST serial .val
abbrev Pure (serial : Nat := 0) := AST serial .pure
abbrev Trm (serial : Nat := 0) := AST serial .trm
abbrev Typ (serial : Nat := 0) := AST serial .typ

namespace Val

def asTrm {serial} (self : Val serial) : Trm serial := .pure (.val self)

end Val

/-- A source value together with the bindings captured when it was evaluated. -/
abbrev ExeVal := Closure (Val ·)
abbrev ExeBindings := NatBindings ExeVal

/-- A source type interpreted in the runtime bindings that give its free paths meaning. -/
structure ExeTyp (serial : Nat) where
  value : Typ serial
  captured : ExeBindings

/-- A source type with its lexical context and captured type bindings. -/
abbrev CompilerTyp := Closure (Typ ·)
abbrev CompilerCtx := NatBindings CompilerTyp

end Lp2lc.Active.SysDDiamond
