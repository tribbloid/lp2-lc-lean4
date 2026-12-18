import «Lp2lc».Active.SysDDiamond.DDiamondDef
import «Lp2lc».Active.NatBindings

namespace Lp2lc.Active.SysDDiamond

open Lp2lc.Active.Util

abbrev AST (n : Nat := 0) (l : Label) :=
  Pre.AST { B := String, I := IndexEncoding.Serial, index := ⟨n⟩ } l

abbrev Binded (n : Nat := 0) (l : Label) :=
  Pre.Binded { B := String, I := IndexEncoding.Serial, index := ⟨n⟩ } l

abbrev Val (n : Nat := 0) := AST n .val
abbrev Pure (n : Nat := 0) := AST n .pure
abbrev Trm (n : Nat := 0) := AST n .trm

/-- Expose the universe hidden by UAST to Iris's pointwise COFE instance. -/
abbrev Typ (n : Nat := 0) : Type 2 := AST n .typ

namespace Val

def asTrm {n} (self : Val n) : Trm n := .pure (.val self)

end Val

/-- A source value together with the bindings captured when it was evaluated. -/
abbrev ExeVal := Closure (Val ·)

/-- A source type with its lexical context and captured type bindings. -/
abbrev CompilerTyp := Closure (Typ ·)

abbrev ExeBindings := NatBindings ExeVal
abbrev Ctx := NatBindings CompilerTyp

end Lp2lc.Active.SysDDiamond
