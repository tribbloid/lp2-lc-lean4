import «Lp2lc».Active.SysDDiamond.Soundness.SemType

namespace Lp2lc.Active.SysDDiamond

/-- Re-express an earlier annotation in a deeper serial scope without changing its meaning. -/
def Weakens {srcDepth dstDepth} (source : Typ srcDepth) (target : Typ dstDepth) : Prop :=
  srcDepth ≤ dstDepth ∧ ∀ env, semVal env source = semVal env target

/-- Each annotation captures exactly the preceding context. Its free references are
realized by the corresponding earlier slots of the runtime environment. -/
def semCtx (depth : Nat) (ctx : Ctx) (env : ExeBindings) (step : Nat) : Prop :=
  match depth, ctx with
  | 0, .empty => True
  | prevDepth + 1, .set prev key entry =>
    (key = prevDepth + 1 ∧ entry.n = prevDepth ∧ entry.captured = prev) ∧
      semCtx prevDepth prev env step ∧ ∃ val, env key = some val ∧ semVal env entry.value step val
  | _, _ => False

def Ctx.HasVar {depth} (ctx : Ctx) (path : Pure depth) (typ : Typ depth) : Prop :=
  match path with
  | .ref _ under => ∃ entry, ctx under.sourceIndex.down = some entry ∧ Weakens entry.value typ
  | .val _ => False

/-- Substitute a stable argument by interpreting the opened output in the extended environment. -/
def Instantiates {depth} (output : Binded depth .typ) (path : Pure depth) (result : Typ depth) : Prop :=
  ∀ env argVal, evalPure env path = some argVal →
    semVal (env.set (depth + 1) argVal) (output.apply .only) = semVal env result

section
variable {depth} (ctx : Ctx)

def SemSub (source target : Typ depth) : Prop :=
  ∀ env step, semCtx depth ctx env step → ∀ val, semVal env source step val → semVal env target step val

def SemTyped (term : Trm depth) (typ : Typ depth) : Prop :=
  ∀ env step, semCtx depth ctx env step → safe (semVal env typ) (eval env term) step

/-- A primitive sees the literal payload, while its result annotation sees the whole argument. -/
def PrimitiveSound (output : Binded depth .typ) (op : String → Val depth) : Prop :=
  ∀ env step argDepth captured repr, semCtx depth ctx env step →
    semVal (env.set (depth + 1) ⟨argDepth, .lit repr, captured⟩) (output.apply .only) step ⟨depth, op repr, env⟩

end

end Lp2lc.Active.SysDDiamond
