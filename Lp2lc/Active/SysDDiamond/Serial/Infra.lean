import «Lp2lc».Active.SysDDiamond.Serial.Def

namespace Lp2lc.Active.SysDDiamond

open Lp2lc.Active.Util

def ExeBindings.asCompilerBindings (self : ExeBindings) : CompilerBindings := ⟨self, .empty⟩

namespace CompilerBindings

def empty : CompilerBindings := ⟨.empty, .empty⟩

section
variable (self : CompilerBindings)

/-- Close the declaration here, but keep a supplied argument in its original scope. -/
def bind {serial} (typ : Typ serial) (argument : Option CompilerPure := none) : CompilerBindings :=
  { self with types := self.types.set (serial + 1) ⟨⟨serial, typ, self⟩, argument⟩ }

def get (index : Nat) : Option (CompilerBinding ⊕ ExeVal) :=
  ((self.types index).map .inl).orElse (λ _ => (self.runtime index).map .inr)

end

instance : CoeFun CompilerBindings (λ _ => Nat → Option (CompilerBinding ⊕ ExeVal)) := ⟨get⟩

instance : Coe ExeBindings CompilerBindings := ⟨ExeBindings.asCompilerBindings⟩

end CompilerBindings

/-- In a declarative context the annotation and any known argument share the preceding scope. -/
def CompilerCtx.extend {serial} (ctx : CompilerCtx) (typ : Typ serial) (path : Option (Pure serial) := none) :
    CompilerCtx :=
  let scope : CompilerBindings := ⟨.empty, ctx⟩
  (scope.bind typ (path.map (⟨serial, ·, scope⟩))).types

/-- Open a function result without rewriting its syntax. For `keep(p)`, the result still
mentions `x.Type` and the new binding links `x` to the caller's `p`. -/
def CompilerTyp.instantiate (callee : CompilerTyp) (argument : CompilerPure) : Option CompilerTyp :=
  match callee.value with
  | .TFn input output => some ⟨callee.serial + 1, output.apply .only, callee.captured.bind input (some argument)⟩
  | _ => none

end Lp2lc.Active.SysDDiamond
