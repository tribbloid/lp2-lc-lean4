import «Lp2lc».Active.SysDDiamond.Soundness.SemType

namespace Lp2lc.Active.SysDDiamond

open Iris Iris.BI

local stepindex Nat

/-- Re-express an earlier annotation at a larger serial index without changing its meaning. -/
def Weakens {srcSerial dstSerial} (source : Typ srcSerial) (target : Typ dstSerial) : Prop :=
  srcSerial ≤ dstSerial ∧ ∀ env, semVal env source = semVal env target

/-- Each annotation captures exactly the preceding context. Its free references are
realized by the corresponding earlier slots of the runtime environment. -/
def semCtx (serial : Nat) (ctx : Ctx) (env : ExeBindings) : SiProp :=
  match serial, ctx with
  | 0, .empty => iprop(True)
  | prevSerial + 1, .set prev key entry =>
    iprop(⌜key = prevSerial + 1 ∧ entry.serial = prevSerial ∧ entry.captured = prev⌝ ∧
      semCtx prevSerial prev env ∧ ∃ val, ⌜env key = some val⌝ ∧ semVal env entry.value val)
  | _, _ => iprop(False)

def Ctx.HasVar {serial} (ctx : Ctx) (path : Pure serial) (typ : Typ serial) : Prop :=
  match path with
  | .ref _ under => ∃ entry, ctx under.sourceIndex.down = some entry ∧ Weakens entry.value typ
  | .val _ => False

/-- Substitute a stable argument by interpreting the opened output in the extended environment. -/
def Instantiates {serial} (output : Binded serial .typ) (path : Pure serial) (result : Typ serial) : Prop :=
  ∀ env argVal, evalPure env path = some argVal →
    semVal (env.set (serial + 1) argVal) (output.apply .only) = semVal env result

section
variable {serial} (ctx : Ctx)

def SemSub (source target : Typ serial) : Prop :=
  ∀ env, semCtx serial ctx env ⊢ ∀ val, semVal env source val → semVal env target val

def SemTyped (term : Trm serial) (typ : Typ serial) : Prop :=
  ∀ env, semCtx serial ctx env ⊢ safe (semVal env typ) (eval env term)

/-- A primitive sees the literal payload, while its result annotation sees the whole argument. -/
def PrimitiveSound (output : Binded serial .typ) (op : String → Val serial) : Prop :=
  ∀ env argSerial captured repr, semCtx serial ctx env ⊢
    semVal (env.set (serial + 1) ⟨argSerial, .lit repr, captured⟩) (output.apply .only) ⟨serial, op repr, env⟩

end

end Lp2lc.Active.SysDDiamond
