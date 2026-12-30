import «Lp2lc».Active.SysDDiamond.Soundness.SemType

namespace Lp2lc.Active.SysDDiamond

/-- Semantic weakening: re-expresses an earlier type annotation `source` at a larger serial index `target` without
changing its semantic value interpretation. -/
def Typ.weakensTo {srcSerial dstSerial} (source : Typ srcSerial) (target : Typ dstSerial) : Prop :=
  srcSerial ≤ dstSerial ∧
    ∀ env (val : ExeVal) step,
      val.canInhabit ⟨_, source, env⟩ step ↔ val.canInhabit ⟨_, target, env⟩ step

/-- Semantic context interpretation relating typing context `ctx` up to `serial` with runtime environment `env` at
step index `step`. Each annotation captures exactly the preceding context, and its free references are realized by the
corresponding earlier slots of `env`[^dot-iris].

[^dot-iris]: Corresponds to `env_oltyped` (`sG⟦ Γ ⟧* ρ`, `theories/iris_extra/lty.v`) and `G⟦ Γ ⟧ ρ`
(`theories/Dot/lr/unary_lr.v`) in `Blaisorblade/dot-iris` v1.0. -/
def ExeBindings.canInhabit (ctx : CompilerCtx) (serial : Nat) (env : ExeBindings) (step : Nat) : Prop :=
  match serial, ctx with
  | 0, .empty => True
  | prevSerial + 1, .set prev key entry =>
    key = prevSerial + 1 ∧ entry.serial = prevSerial ∧ entry.captured = prev ∧
      env.canInhabit prev prevSerial step ∧
      ∃ val,
        env key = some val ∧ val.canInhabit ⟨_, entry.value, env⟩ step
  | _, _ => False

/-- Resolve a reference in its lexical scope. A literal occupies no parameter slot. -/
def Pure.lookup {serial} (path : Pure serial) (ctx : CompilerCtx) : Option CompilerTyp :=
  match path with
  | .ref _ under => ctx under.sourceIndex.down
  | .val _ => none

/-- Looks up a lexical variable reference `path` in `typ.captured` and weakens its stored annotation to `typ.value`. -/
def CompilerTyp.hasVariable {serial} (typ : CompilerTyp) (path : Pure serial) : Prop :=
  typ.serial = serial ∧
    ∃ entry,
      path.lookup typ.captured = some entry ∧ entry.value.weakensTo typ.value

/-- Semantic subtyping judgment: `source` and `target` share a lexical typing context, and under every runtime
environment satisfying that context, every value satisfying `source` also satisfies `target`[^dot-iris].

[^dot-iris]: Corresponds to `istpd` (`Γ ⊨ T1 <:[ i ] T2`) / `sstpd` (`Γ s⊨ T1 <:[ i ] T2`) in `Blaisorblade/dot-iris`
v1.0 (`theories/Dot/lr/unary_lr.v`). -/
def Typ.isSemanticSubtype {serial} (ctx : CompilerCtx) (source target : Typ serial) : Prop :=
  ∀ env step,
    env.canInhabit ctx serial step →
      ∀ val : ExeVal,
        val.canInhabit ⟨_, source, env⟩ step →
          val.canInhabit ⟨_, target, env⟩ step

/-- Semantic typing judgment: under every runtime environment satisfying `typ.captured`, evaluating `term` is safe with
postcondition `typ`[^dot-iris].

[^dot-iris]: Corresponds to `ietp` (`Γ ⊨ e : T`) / `setp` (`Γ s⊨ e : τ`) in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/lr/unary_lr.v`). -/
def Trm.isSemanticallyTyped {serial} (term : Trm serial) (typ : CompilerTyp) : Prop :=
  typ.serial = serial ∧
    ∀ env step,
      env.canInhabit typ.captured serial step →
        (term.evaluate env).isSafe (ExeVal.canInhabit ⟨_, typ.value, env⟩) step

namespace Binded

section
variable {serial} (output : Binded serial .typ)

/-- Open the dependent result type and bind its parameter to the actual argument closure. -/
private def instantiate (env : ExeBindings) (argVal : ExeVal) : ExeTyp :=
  ⟨_, output.apply .only, env.set (serial + 1) argVal⟩

/-- Semantic path substitution: substitutes a stable argument `path` into dependent output type `output` by equating
the opened output in the extended environment with `result`[^dot-iris].

[^dot-iris]: Corresponds to semantic path substitution `opSubst` (`T .sTp[ p /]`, `theories/Dot/lr/unary_lr.v`) and
path replacement (`theories/Dot/syn/path_repl.v`) in `Blaisorblade/dot-iris` v1.0. -/
def instantiatesTo (path : Pure serial) (result : Typ serial) : Prop :=
  ∀ env argVal,
    path.evaluate env = some argVal →
      ∀ (val : ExeVal) step,
        val.canInhabit (output.instantiate env argVal) step ↔
          val.canInhabit ⟨_, result, env⟩ step

/-- Semantic soundness obligation for a primitive function callback `op` against its declared dependent result type
`output`. The primitive sees the literal payload, while its result annotation sees the whole argument[^dot-iris].

[^dot-iris]: Analogous to `un_op_semtype` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/prims_lr.v`). -/
def isSatisfiedByPrimitive (ctx : CompilerCtx) (op : String → Val serial) : Prop :=
  ∀ (env : ExeBindings) argSerial captured repr step,
    env.canInhabit ctx serial step →
      (⟨serial, op repr, env⟩ : ExeVal).canInhabit (output.instantiate env ⟨argSerial, .lit repr, captured⟩) step

end

end Binded

end Lp2lc.Active.SysDDiamond
