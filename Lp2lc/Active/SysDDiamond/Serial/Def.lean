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

/-- Syntax indexed by a lexical serial together with its captured bindings. -/
structure Scoped (TValue : Nat → UAST) (TBindings : Type 2) where
  serial : Nat
  value : TValue serial
  captured : TBindings

/-- A source value together with the bindings captured when it was evaluated. -/
structure ExeVal extends Scoped (Val ·) (NatBindings ExeVal)
abbrev ExeBindings := NatBindings ExeVal

/-- A source type with its lexical context and captured type bindings. -/
structure CompilerTyp extends Scoped (Typ ·) (NatBindings CompilerTyp)
abbrev CompilerCtx := NatBindings CompilerTyp

/-- A source type interpreted in the runtime bindings that give its free paths meaning. -/
structure ExeTyp extends Scoped (Typ ·) ExeBindings

end Lp2lc.Active.SysDDiamond

/-- Close a fresh type over the current context. Use `set` directly for an existing compiler type. -/
def Lp2lc.Active.Util.NatBindings.extend {serial} (self : SysDDiamond.CompilerCtx) (value : SysDDiamond.Typ serial) :=
  self.set (serial + 1) ⟨serial, value, self⟩
