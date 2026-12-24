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

mutual

/-- A source type with its lexical context, including delayed substitutions. -/
structure CompilerTyp where
  serial : Nat
  value : Typ serial
  captured : CompilerBindings

/-- A stable argument in the caller's scope, which can differ from the parameter's scope. -/
structure CompilerPure where
  serial : Nat
  value : Pure serial
  captured : CompilerBindings

/-- A formal parameter retains its declared type even when the actual argument is known. -/
structure CompilerBinding where
  typ : CompilerTyp
  argument : Option CompilerPure

/-- Runtime imports seed inference and lambda parameters introduce hypothetical types. -/
structure CompilerBindings where
  runtime : ExeBindings
  types : NatBindings CompilerBinding

end

/-- Lexical assumptions and definitions, indexed by the parameter's source slot. -/
abbrev CompilerCtx := NatBindings CompilerBinding

end Lp2lc.Active.SysDDiamond
