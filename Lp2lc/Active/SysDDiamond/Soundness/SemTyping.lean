import «Lp2lc».Active.SysDDiamond.Serial.Infra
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

/-- The earlier environment gives every reference in scope the same value as the extended one. -/
def ExeBindings.agreesThrough (prior : ExeBindings) (serial : Nat) (env : ExeBindings) : Prop :=
  ∀ index,
    index ≤ serial → prior index = env index

/-- Only arguments in the declaration's own scope can be used as lexical aliases. -/
private def CompilerPure.sharesScope (saved : CompilerPure) (declaration : CompilerTyp) : Prop :=
  saved.serial = declaration.serial ∧ saved.captured = declaration.captured

/-- A known argument was evaluated before its parameter was bound. In particular a source
value captures that earlier environment, never the slot containing the value itself. -/
private def CompilerTyp.realizesArgument (declaration : CompilerTyp) (argument : Option CompilerPure)
    (env : ExeBindings) (val : ExeVal) : Prop :=
  match argument with
  | none => True
  | some saved =>
    saved.sharesScope declaration ∧
      ∃ prior : ExeBindings,
        prior.agreesThrough saved.serial env ∧ saved.value.evaluate prior = some val

namespace CompilerCtx

/-- Semantic context interpretation relating typing context `ctx` up to `serial` with runtime environment `env`.
Each annotation captures exactly the preceding context, and its free references are realized by the corresponding
earlier slots of `env`. A known binding also realizes its recorded argument[^dot-iris].

[^dot-iris]: Corresponds to `env_oltyped` (`sG⟦ Γ ⟧* ρ`, `theories/iris_extra/lty.v`) and `G⟦ Γ ⟧ ρ`
(`theories/Dot/lr/unary_lr.v`) in `Blaisorblade/dot-iris` v1.0. -/
def isSemanticallySatisfiedBy (ctx : CompilerCtx) (serial : Nat) (env : ExeBindings) : SiProp :=
  match serial, ctx with
  | 0, .empty => iprop(True)
  | prevSerial + 1, .set prev key ⟨entry, argument⟩ =>
    iprop(⌜key = prevSerial + 1 ∧ entry.serial = prevSerial ∧ entry.captured = ⟨.empty, prev⟩⌝ ∧
      isSemanticallySatisfiedBy prev prevSerial env ∧
      ∃ val,
        ⌜entry.realizesArgument argument env val⌝ ∧
        ⌜env key = some val⌝ ∧ (ExeTyp.mk entry.value env).isSemanticallySatisfiedBy val)
  | _, _ => iprop(False)

section
variable {serial} (ctx : CompilerCtx) (path : Pure serial)

/-- Only a parameter reference can name an entry of the lexical context. -/
private def bindingFor : Option CompilerBinding :=
  match path with
  | .ref _ under => ctx under.sourceIndex.down
  | .val _ => none

/-- Looks up a lexical variable reference `path` in typing context `ctx` and weakens its stored annotation to `typ`. -/
def hasVariable (typ : Typ serial) : Prop :=
  ∃ entry,
    ctx.bindingFor path = some entry ∧ entry.typ.value.weakensTo typ

/-- For `x = p`, recognize the original parameter of `p` under further binders. For a value,
transport its guarded selection from the scope before `x` was bound to the current scope. -/
def aliasesSelection (replacement : Pure serial) : Prop :=
  ∃ declaration saved,
    ctx.bindingFor path = some ⟨declaration, some saved⟩ ∧ saved.sharesScope declaration ∧
    match saved.value, replacement with
    | .ref _ original, .ref _ current => original.sourceIndex.down = current.sourceIndex.down
    | .val (.onlyTypeDef _), .val (.onlyTypeDef _) =>
      ∀ (prior : ExeBindings) env,
        prior.agreesThrough saved.serial env →
          (ExeTyp.mk (.TOnlySelection saved.value) prior).isSemanticallySatisfiedBy =
            (ExeTyp.mk (.TOnlySelection replacement) env).isSemanticallySatisfiedBy
    | _, _ => False

end

end CompilerCtx

/-- Semantic subtyping judgment: under every runtime environment satisfying `ctx`, every value satisfying `source` also
satisfies `target`[^dot-iris].

[^dot-iris]: Corresponds to `istpd` (`Γ ⊨ T1 <:[ i ] T2`) / `sstpd` (`Γ s⊨ T1 <:[ i ] T2`) in `Blaisorblade/dot-iris`
v1.0 (`theories/Dot/lr/unary_lr.v`). -/
def Typ.isSemanticSubtype {serial} (source : Typ serial) (ctx : CompilerCtx) (target : Typ serial) : Prop :=
  ∀ env,
    ctx.isSemanticallySatisfiedBy serial env ⊢
      ∀ val,
        (ExeTyp.mk source env).isSemanticallySatisfiedBy val → (ExeTyp.mk target env).isSemanticallySatisfiedBy val

/-- Semantic typing judgment: under every runtime environment satisfying `ctx`, evaluating `term` is safe with
postcondition `typ`[^dot-iris].

[^dot-iris]: Corresponds to `ietp` (`Γ ⊨ e : T`) / `setp` (`Γ s⊨ e : τ`) in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/lr/unary_lr.v`). -/
def Trm.isSemanticallyTyped {serial} (term : Trm serial) (ctx : CompilerCtx) (typ : Typ serial) : Prop :=
  ∀ env,
    ctx.isSemanticallySatisfiedBy serial env ⊢
      (term.evaluate env).isSafe (ExeTyp.mk typ env).isSemanticallySatisfiedBy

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
