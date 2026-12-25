import «Lp2lc».Active.SysDDiamond.Soundness.SemTyping

namespace Lp2lc.Active.SysDDiamond

open Iris Iris.BI

local stepindex Nat

namespace Pure

/-- Semantic pure-path typing judgment: stable paths must resolve to a value satisfying `typ` even at step index zero,
where `RecOpt.isSafe` alone is vacuous[^dot-iris].

[^dot-iris]: Corresponds to `iptp` (`Γ ⊨p p : T , i`) / `sptp` (`Γ s⊨p p : τ , i`) built on `path_wp` in
`Blaisorblade/dot-iris` v1.0 (`theories/Dot/lr/unary_lr.v`, `theories/Dot/lr/path_wp.v`). -/
def isSemanticallyTyped {serial} (path : Pure serial) (typ : CompilerTyp) : Prop :=
  typ.serial = serial ∧
    ∀ env,
      CompilerCtx.isSemanticallySatisfiedBy typ.captured serial env ⊢
        ∃ val,
          ⌜path.evaluate env = some val⌝ ∧ (ExeTyp.mk typ.value env).isSemanticallySatisfiedBy val

/-- Semantic compatibility lemma for variable lookup in a typing context[^dot-iris].

[^dot-iris]: Corresponds to `sP_Var` / `P_Var` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/binding_lr.v`). -/
def semanticTypingVariable : Prop :=
  ∀ {serial} {path : Pure serial} {typ : CompilerTyp},
    typ.hasVariable path → path.isSemanticallyTyped typ

/-- Semantic compatibility lemma for pure-path subsumption[^dot-iris].

[^dot-iris]: Corresponds to `sP_Sub` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/path_repl_lr.v`). -/
def semanticTypingSubsumption : Prop :=
  ∀ {serial} {source : CompilerTyp} {target} {path : Pure serial},
    path.isSemanticallyTyped source → source.isSemanticSubtype target → path.isSemanticallyTyped target

/-- Semantic compatibility lemma for literal values[^dot-iris].

[^dot-iris]: Analogous to `sP_Nat_I` / `sP_Bool_I` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/prims_lr.v`). -/
def semanticTypingLiteral : Prop :=
  ∀ {serial} {ctx} (repr : String),
    isSemanticallyTyped (serial := serial) (.val (.lit repr)) ⟨serial, .TLit, ctx⟩

/-- Semantic compatibility lemma for dependent function values[^dot-iris].

[^dot-iris]: Corresponds to `sT_All_I` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/binding_lr.v`). -/
def semanticTypingFunction : Prop :=
  ∀ {serial} {ctx : CompilerCtx} {input} {output : Binded serial .typ} {body : Binded serial .trm},
    Trm.isSemanticallyTyped (body.apply .only) ⟨serial + 1, output.apply .only, ctx.extend input⟩ →
      isSemanticallyTyped (.val (.fn input output body)) ⟨serial, .TFn input output, ctx⟩

/-- Semantic compatibility lemma for primitive function values satisfying their declared dependent output type. -/
def semanticTypingPrimitiveFunction : Prop :=
  ∀ {serial} {ctx} {output : Binded serial .typ} {op},
    output.isSatisfiedByPrimitive ctx op →
      isSemanticallyTyped (.val (.fnPrimitive output op)) ⟨serial, .TFn .TLit output, ctx⟩

/-- Semantic compatibility lemma for singleton type-member definitions[^dot-iris].

[^dot-iris]: Analogous to `sD_Typ_Abs` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/defs_lr.v`). -/
def semanticTypingOnlyTypeDefinition : Prop :=
  ∀ {serial} {ctx} {typ : Typ serial},
    isSemanticallyTyped (.val (.onlyTypeDef typ)) ⟨serial, .TOnlyMember typ typ, ctx⟩

end Pure

namespace CompilerTyp

/-- Semantic call-site judgment sharing the evaluated argument across all matching overloads of `callee`. -/
def hasSemanticCallResult {serial} (callee : CompilerTyp) (arg : Trm serial) (result : CompilerTyp) : Prop :=
  callee.serial = serial ∧ result.serial = serial ∧ callee.captured = result.captured ∧
    ∀ env,
      CompilerCtx.isSemanticallySatisfiedBy callee.captured serial env ⊢ (arg.evaluate env).isSafe (λ argVal =>
        iprop(∀ fnVal,
          (ExeTyp.mk callee.value env).isSemanticallySatisfiedBy fnVal →
            (fnVal.apply argVal).isSafe (ExeTyp.mk result.value env).isSemanticallySatisfiedBy))

/-- Reflexivity of semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `sStp_Refl` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeReflexive : Prop :=
  ∀ {typ : CompilerTyp},
    typ.isSemanticSubtype typ

/-- Transitivity of semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `sStp_Trans` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeTransitive : Prop :=
  ∀ {source middle : CompilerTyp} {target},
    source.isSemanticSubtype middle → middle.isSemanticSubtype target → source.isSemanticSubtype target

/-- Top-type upper bound in semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `sStp_Top` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeTop : Prop :=
  ∀ {typ : CompilerTyp},
    typ.isSemanticSubtype { typ with value := .TTop }

/-- Bottom-type lower bound in semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `sBot_Stp` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeBottom : Prop :=
  ∀ {typ : CompilerTyp},
    isSemanticSubtype { typ with value := .TBot } typ

/-- Left projection of intersection types in semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `sAnd1_Stp` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeAndLeft : Prop :=
  ∀ {serial} {ctx} {leftTyp rightTyp : Typ serial},
    isSemanticSubtype ⟨serial, .TAnd leftTyp rightTyp, ctx⟩ ⟨serial, leftTyp, ctx⟩

/-- Right projection of intersection types in semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `sAnd2_Stp` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeAndRight : Prop :=
  ∀ {serial} {ctx} {leftTyp rightTyp : Typ serial},
    isSemanticSubtype ⟨serial, .TAnd leftTyp rightTyp, ctx⟩ ⟨serial, rightTyp, ctx⟩

/-- Introduction of intersection types in semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `sStp_And` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeAndIntroduction : Prop :=
  ∀ {source : CompilerTyp} {leftTyp rightTyp},
    source.isSemanticSubtype { source with value := leftTyp } →
      source.isSemanticSubtype { source with value := rightTyp } →
      source.isSemanticSubtype { source with value := .TAnd leftTyp rightTyp }

/-- Left injection into union types in semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `sStp_Or1` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeOrLeft : Prop :=
  ∀ {serial} {ctx} {leftTyp rightTyp : Typ serial},
    isSemanticSubtype ⟨serial, leftTyp, ctx⟩ ⟨serial, .TOr leftTyp rightTyp, ctx⟩

/-- Right injection into union types in semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `sStp_Or2` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeOrRight : Prop :=
  ∀ {serial} {ctx} {leftTyp rightTyp : Typ serial},
    isSemanticSubtype ⟨serial, rightTyp, ctx⟩ ⟨serial, .TOr leftTyp rightTyp, ctx⟩

/-- Elimination of union types in semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `sOr_Stp` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeOrElimination : Prop :=
  ∀ {target : CompilerTyp} {leftTyp rightTyp},
    isSemanticSubtype { target with value := leftTyp } target →
      isSemanticSubtype { target with value := rightTyp } target →
      isSemanticSubtype { target with value := .TOr leftTyp rightTyp } target

/-- Tightens an intersection of two type-member bounds by joining lower bounds and meeting upper bounds[^dot-iris].

[^dot-iris]: Generalizes `sAnd_Typ_Stp_Distr` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeAndMemberTighten : Prop :=
  ∀ {serial} {ctx} {lower₁ lower₂ upper₁ upper₂ : Typ serial},
    isSemanticSubtype ⟨serial, .TAnd (.TOnlyMember lower₁ upper₁) (.TOnlyMember lower₂ upper₂), ctx⟩
      ⟨serial, .TOnlyMember (.TOr lower₁ lower₂) (.TAnd upper₁ upper₂), ctx⟩

/-- Variance rule for type-member bounds in semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `sTyp_Stp_Typ` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeMember : Prop :=
  ∀ {serial} {ctx} {lower₁ lower₂ upper₁ upper₂ : Typ serial},
    isSemanticSubtype ⟨serial, lower₂, ctx⟩ ⟨serial, lower₁, ctx⟩ →
      isSemanticSubtype ⟨serial, upper₁, ctx⟩ ⟨serial, upper₂, ctx⟩ →
      isSemanticSubtype ⟨serial, .TOnlyMember lower₁ upper₁, ctx⟩ ⟨serial, .TOnlyMember lower₂ upper₂, ctx⟩

/-- Contravariant/covariant subtyping rule for dependent function types[^dot-iris].

[^dot-iris]: Corresponds to `sAll_Stp_All` / `All_Stp_All` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeFunction : Prop :=
  ∀ {serial} {ctx : CompilerCtx} {input₁ input₂ : Typ serial} {output₁ output₂ : Binded serial .typ},
    isSemanticSubtype ⟨serial, input₂, ctx⟩ ⟨serial, input₁, ctx⟩ →
      isSemanticSubtype ⟨serial + 1, output₁.apply .only, ctx.extend input₂⟩
        ⟨serial + 1, output₂.apply .only, ctx.extend input₂⟩ →
      isSemanticSubtype ⟨serial, .TFn input₁ output₁, ctx⟩ ⟨serial, .TFn input₂ output₂, ctx⟩

/-- Semantic compatibility lemma introducing a type selection from its declared lower bound[^dot-iris].

[^dot-iris]: Corresponds to `sStp_Sel` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeSelectionLower : Prop :=
  ∀ {serial} {ctx} {lowerTyp upperTyp} {path : Pure serial},
    path.isSemanticallyTyped ⟨serial, .TOnlyMember lowerTyp upperTyp, ctx⟩ →
      isSemanticSubtype ⟨serial, lowerTyp, ctx⟩ ⟨serial, .TOnlySelection path, ctx⟩

/-- Semantic compatibility lemma eliminating a type selection to its guarded upper bound `TLater upperTyp`[^dot-iris].

[^dot-iris]: Corresponds to `sSel_Stp` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeSelectionUpper : Prop :=
  ∀ {serial} {ctx} {lowerTyp upperTyp} {path : Pure serial},
    path.isSemanticallyTyped ⟨serial, .TOnlyMember lowerTyp upperTyp, ctx⟩ →
      isSemanticSubtype ⟨serial, .TOnlySelection path, ctx⟩ ⟨serial, .TLater upperTyp, ctx⟩

/-- Semantic compatibility lemma for dependent function calls with a stable pure argument[^dot-iris].

[^dot-iris]: Corresponds to `sT_All_E_p` / `T_All_E_p` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/path_repl_lr.v`). -/
def semanticCallPure : Prop :=
  ∀ {serial} {ctx} {input result} {output : Binded serial .typ} {path : Pure serial},
    path.isSemanticallyTyped ⟨serial, input, ctx⟩ → output.instantiatesTo path result →
      hasSemanticCallResult ⟨serial, .TFn input output, ctx⟩ (.pure path) ⟨serial, result, ctx⟩

/-- Semantic compatibility lemma for dependent function calls with an impure argument via avoidance: widens under the
actual argument type, reversing the order in negative positions[^dot-iris].

[^dot-iris]: Analogous to `sT_All_E` / `T_All_E` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/binding_lr.v`). -/
def semanticCallAvoid : Prop :=
  ∀ {serial} {ctx : CompilerCtx} {input argTyp result : Typ serial} {output : Binded serial .typ} {arg : Trm serial}
      {wide : Typ (serial + 1)},
    arg.isSemanticallyTyped ⟨serial, argTyp, ctx⟩ →
      isSemanticSubtype ⟨serial, argTyp, ctx⟩ ⟨serial, input, ctx⟩ →
      isSemanticSubtype ⟨serial + 1, output.apply .only, ctx.extend argTyp⟩ ⟨serial + 1, wide, ctx.extend argTyp⟩ →
      result.weakensTo wide →
      hasSemanticCallResult ⟨serial, .TFn input output, ctx⟩ arg ⟨serial, result, ctx⟩

/-- Semantic compatibility lemma for call-site subsumption, projecting a single applicable intersection branch,
including inside a union. -/
def semanticCallSubsumption : Prop :=
  ∀ {serial} {source target : CompilerTyp} {result} {arg : Trm serial},
    source.isSemanticSubtype target → target.hasSemanticCallResult arg result →
      source.hasSemanticCallResult arg result

/-- Semantic compatibility lemma combining call results across an intersection callee. -/
def semanticCallAnd : Prop :=
  ∀ {serial} {ctx} {result₁ result₂ callee₁ callee₂ : Typ serial} {arg : Trm serial},
    hasSemanticCallResult ⟨serial, callee₁, ctx⟩ arg ⟨serial, result₁, ctx⟩ →
      hasSemanticCallResult ⟨serial, callee₂, ctx⟩ arg ⟨serial, result₂, ctx⟩ →
      hasSemanticCallResult ⟨serial, .TAnd callee₁ callee₂, ctx⟩ arg ⟨serial, .TAnd result₁ result₂, ctx⟩

/-- Semantic compatibility lemma combining call results across a union callee. -/
def semanticCallOr : Prop :=
  ∀ {serial} {ctx} {result₁ result₂ callee₁ callee₂ : Typ serial} {arg : Trm serial},
    hasSemanticCallResult ⟨serial, callee₁, ctx⟩ arg ⟨serial, result₁, ctx⟩ →
      hasSemanticCallResult ⟨serial, callee₂, ctx⟩ arg ⟨serial, result₂, ctx⟩ →
      hasSemanticCallResult ⟨serial, .TOr callee₁ callee₂, ctx⟩ arg ⟨serial, .TOr result₁ result₂, ctx⟩

end CompilerTyp

namespace Trm

/-- Semantic compatibility lemma for term subsumption[^dot-iris].

[^dot-iris]: Corresponds to `sT_Sub` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/binding_lr.v`). -/
def semanticTypingSubsumption : Prop :=
  ∀ {serial} {source : CompilerTyp} {target} {term : Trm serial},
    term.isSemanticallyTyped source → source.isSemanticSubtype target → term.isSemanticallyTyped target

/-- Semantic compatibility lemma lifting a semantically well-typed pure path to a term[^dot-iris].

[^dot-iris]: Corresponds to `suT_Path` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/lr/sem_unstamped_typing.v`). -/
def semanticTypingPure : Prop :=
  ∀ {serial} {typ} {path : Pure serial},
    path.isSemanticallyTyped typ → isSemanticallyTyped (.pure path) typ

/-- Semantic compatibility lemma eliminating `TLater` via one evaluation step of `skip`[^dot-iris].

[^dot-iris]: Corresponds to `sT_Skip` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/binding_lr.v`). -/
def semanticTypingSkip : Prop :=
  ∀ {serial} {ctx} {typ} {term : Trm serial},
    term.isSemanticallyTyped ⟨serial, .TLater typ, ctx⟩ → isSemanticallyTyped (.skip term) ⟨serial, typ, ctx⟩

/-- Semantic compatibility lemma combining a semantically typed callee with a semantic call result[^dot-iris].

[^dot-iris]: Analogous to `sT_All_E` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/binding_lr.v`). -/
def semanticTypingApply : Prop :=
  ∀ {serial} {callee : CompilerTyp} {result} {arg fn : Trm serial},
    fn.isSemanticallyTyped callee → callee.hasSemanticCallResult arg result →
      isSemanticallyTyped (.apply fn arg) result

end Trm

end Lp2lc.Active.SysDDiamond

namespace Lp2lc.Active.Util.RecOpt

open Iris Iris.BI

local stepindex Nat

/-- Adequacy of `RecOpt.isSafe`: a globally safe computation never yields stuck (`.yield none`) for any fuel
bound[^dot-iris].

[^dot-iris]: Corresponds to `wp_adequacy` / `wp_safe` in `Blaisorblade/dot-iris` v1.0
(`theories/pure_program_logic/adequacy.v`). -/
def safetyAdequacy : Prop :=
  ∀ {post} {run : RecOpt SysDDiamond.ExeVal},
    (⊢ run.isSafe post) →
      ∀ fuel : Nat,
        run fuel ≠ .yield none

/-- Value adequacy of `RecOpt.isSafe`: whenever a globally safe computation yields `some val`, `post val` holds at every
step index[^dot-iris].

[^dot-iris]: Corresponds to `wp_adequacy` in `Blaisorblade/dot-iris` v1.0
(`theories/pure_program_logic/adequacy.v`). -/
def safetyValueAdequacy : Prop :=
  ∀ {post} {run : RecOpt SysDDiamond.ExeVal} {val},
    (⊢ run.isSafe post) →
      ∀ {fuel},
        run fuel = .yield (some val) → ⊢ post val

end Lp2lc.Active.Util.RecOpt
