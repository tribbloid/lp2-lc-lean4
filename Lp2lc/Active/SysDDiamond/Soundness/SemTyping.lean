import «Lp2lc».Active.SysDDiamond.Soundness.SemType

namespace Lp2lc.Active.SysDDiamond

open Iris Iris.BI

local stepindex Nat

/-- Semantic weakening: re-expresses an earlier type annotation `source` at a larger serial index `target` without
changing its semantic value interpretation. -/
def Typ.weakensTo {srcSerial dstSerial} (source : Typ srcSerial) (target : Typ dstSerial) : Prop :=
  srcSerial ≤ dstSerial ∧
    ∀ env,
      (ExeTyp.mk source env).isSemanticallySatisfiedBy = (ExeTyp.mk target env).isSemanticallySatisfiedBy

/-- Semantic context interpretation relating typing context `ctx` up to `serial` with runtime environment `env`.
Each annotation captures exactly the preceding context, and its free references are realized by the corresponding
earlier slots of `env`[^dot-iris].

[^dot-iris]: Corresponds to `env_oltyped` (`sG⟦ Γ ⟧* ρ`, `theories/iris_extra/lty.v`) and `G⟦ Γ ⟧ ρ`
(`theories/Dot/lr/unary_lr.v`) in `Blaisorblade/dot-iris` v1.0. -/
def CompilerCtx.isSemanticallySatisfiedBy (ctx : CompilerCtx) (serial : Nat) (env : ExeBindings) : SiProp :=
  match serial, ctx with
  | 0, .empty => iprop(True)
  | prevSerial + 1, .set prev key entry =>
    iprop(⌜key = prevSerial + 1 ∧ entry.serial = prevSerial ∧ entry.captured = prev⌝ ∧
      isSemanticallySatisfiedBy prev prevSerial env ∧
      ∃ val,
        ⌜env key = some val⌝ ∧ (ExeTyp.mk entry.value env).isSemanticallySatisfiedBy val)
  | _, _ => iprop(False)

namespace CompilerTyp

/-- Looks up a lexical variable reference `path` in `typ.captured` and weakens its stored annotation to `typ.value`. -/
def hasVariable {serial} (typ : CompilerTyp) (path : Pure serial) : Prop :=
  typ.serial = serial ∧
    match path with
    | .ref _ under =>
      ∃ entry,
        typ.captured under.sourceIndex.down = some entry ∧ entry.value.weakensTo typ.value
    | .val _ => False

/-- Semantic subtyping judgment: `source` and `target` share a lexical typing context, and under every runtime
environment satisfying that context, every value satisfying `source` also satisfies `target`[^dot-iris].

[^dot-iris]: Corresponds to `istpd` (`Γ ⊨ T1 <:[ i ] T2`) / `sstpd` (`Γ s⊨ T1 <:[ i ] T2`) in `Blaisorblade/dot-iris`
v1.0 (`theories/Dot/lr/unary_lr.v`). -/
def isSemanticSubtype (source target : CompilerTyp) : Prop :=
  source.serial = target.serial ∧ source.captured = target.captured ∧
    ∀ env,
      CompilerCtx.isSemanticallySatisfiedBy source.captured source.serial env ⊢
        ∀ val,
          (ExeTyp.mk source.value env).isSemanticallySatisfiedBy val →
            (ExeTyp.mk target.value env).isSemanticallySatisfiedBy val

end CompilerTyp

/-- Semantic typing judgment: under every runtime environment satisfying `typ.captured`, evaluating `term` is safe with
postcondition `typ`[^dot-iris].

[^dot-iris]: Corresponds to `ietp` (`Γ ⊨ e : T`) / `setp` (`Γ s⊨ e : τ`) in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/lr/unary_lr.v`). -/
def Trm.isSemanticallyTyped {serial} (term : Trm serial) (typ : CompilerTyp) : Prop :=
  typ.serial = serial ∧
    ∀ env,
      CompilerCtx.isSemanticallySatisfiedBy typ.captured serial env ⊢
        (term.evaluate env).isSafe (ExeTyp.mk typ.value env).isSemanticallySatisfiedBy

namespace Binded

section
variable {serial} (output : Binded serial .typ)

/-- Open the dependent result type and bind its parameter to the actual argument closure. -/
private def instantiate (env : ExeBindings) (argVal : ExeVal) : ExeTyp (serial + 1) :=
  ⟨output.apply .only, env.set (serial + 1) argVal⟩

/-- Semantic path substitution: substitutes a stable argument `path` into dependent output type `output` by equating
the opened output in the extended environment with `result`[^dot-iris].

[^dot-iris]: Corresponds to semantic path substitution `opSubst` (`T .sTp[ p /]`, `theories/Dot/lr/unary_lr.v`) and
path replacement (`theories/Dot/syn/path_repl.v`) in `Blaisorblade/dot-iris` v1.0. -/
def instantiatesTo (path : Pure serial) (result : Typ serial) : Prop :=
  ∀ env argVal,
    path.evaluate env = some argVal →
      (output.instantiate env argVal).isSemanticallySatisfiedBy =
        (ExeTyp.mk result env).isSemanticallySatisfiedBy

/-- Semantic soundness obligation for a primitive function callback `op` against its declared dependent result type
`output`. The primitive sees the literal payload, while its result annotation sees the whole argument[^dot-iris].

[^dot-iris]: Analogous to `un_op_semtype` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/prims_lr.v`). -/
def isSatisfiedByPrimitive (ctx : CompilerCtx) (op : String → Val serial) : Prop :=
  ∀ env argSerial captured repr,
    ctx.isSemanticallySatisfiedBy serial env ⊢
      (output.instantiate env ⟨argSerial, .lit repr, captured⟩).isSemanticallySatisfiedBy ⟨serial, op repr, env⟩

end

end Binded

end Lp2lc.Active.SysDDiamond
