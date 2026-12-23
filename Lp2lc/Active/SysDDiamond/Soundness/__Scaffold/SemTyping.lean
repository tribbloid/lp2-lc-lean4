import «Lp2lc».Active.SysDDiamond.Soundness.SemTyping

namespace Lp2lc.Active.SysDDiamond

open Iris Iris.BI

local stepindex Nat

namespace Pure

/-- Semantic pure-path typing judgment: stable paths must resolve to a value satisfying `typ` even at step index zero,
where `RecOpt.isSafe` alone is vacuous[^dot-iris].

[^dot-iris]: Corresponds to `iptp` (`Γ ⊨p p : T , i`) / `sptp` (`Γ s⊨p p : τ , i`) built on `path_wp` in
`Blaisorblade/dot-iris` v1.0 (`theories/Dot/lr/unary_lr.v`, `theories/Dot/lr/path_wp.v`). -/
def isSemanticallyTyped {serial} (path : Pure serial) (ctx : CompilerCtx) (typ : Typ serial) : Prop :=
  ∀ env,
    ctx.isSemanticallySatisfiedBy serial env ⊢
      ∃ val,
        ⌜path.evaluate env = some val⌝ ∧ (ExeTyp.mk typ env).isSemanticallySatisfiedBy val

/-- Semantic compatibility lemma for variable lookup in a typing context[^dot-iris].

[^dot-iris]: Corresponds to `sP_Var` / `P_Var` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/binding_lr.v`). -/
def semanticTypingVariable : Prop :=
  ∀ {serial} {ctx} {path : Pure serial} {typ},
    ctx.hasVariable path typ → path.isSemanticallyTyped ctx typ

/-- Semantic compatibility lemma for pure-path subsumption[^dot-iris].

[^dot-iris]: Corresponds to `sP_Sub` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/path_repl_lr.v`). -/
def semanticTypingSubsumption : Prop :=
  ∀ {serial} {ctx} {source : Typ serial} {target} {path : Pure serial},
    path.isSemanticallyTyped ctx source → source.isSemanticSubtype ctx target → path.isSemanticallyTyped ctx target

/-- Semantic compatibility lemma for literal values[^dot-iris].

[^dot-iris]: Analogous to `sP_Nat_I` / `sP_Bool_I` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/prims_lr.v`). -/
def semanticTypingLiteral : Prop :=
  ∀ {serial} {ctx} (repr : String),
    isSemanticallyTyped (serial := serial) (.val (.lit repr)) ctx .TLit

/-- Semantic compatibility lemma for dependent function values[^dot-iris].

[^dot-iris]: Corresponds to `sT_All_I` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/binding_lr.v`). -/
def semanticTypingFunction : Prop :=
  ∀ {serial} {ctx} {input} {output : Binded serial .typ} {body : Binded serial .trm},
    Trm.isSemanticallyTyped (body.apply .only) (ctx.extend input) (output.apply .only) →
      isSemanticallyTyped (.val (.fn input output body)) ctx (.TFn input output)

/-- Semantic compatibility lemma for primitive function values satisfying their declared dependent output type. -/
def semanticTypingPrimitiveFunction : Prop :=
  ∀ {serial} {ctx} {output : Binded serial .typ} {op},
    output.isSatisfiedByPrimitive ctx op →
      isSemanticallyTyped (.val (.fnPrimitive output op)) ctx (.TFn .TLit output)

/-- Semantic compatibility lemma for singleton type-member definitions[^dot-iris].

[^dot-iris]: Analogous to `sD_Typ_Abs` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/defs_lr.v`). -/
def semanticTypingOnlyTypeDefinition : Prop :=
  ∀ {serial} {ctx} {typ : Typ serial},
    isSemanticallyTyped (.val (.onlyTypeDef typ)) ctx (.TOnlyMember typ typ)

end Pure

namespace Typ

/-- Semantic call-site judgment sharing the evaluated argument across all matching overloads of `callee`. -/
def hasSemanticCallResult {serial} (callee : Typ serial) (ctx : CompilerCtx) (arg : Trm serial) (result : Typ serial) : Prop :=
  ∀ env,
    ctx.isSemanticallySatisfiedBy serial env ⊢ (arg.evaluate env).isSafe (λ argVal =>
      iprop(∀ fnVal,
        (ExeTyp.mk callee env).isSemanticallySatisfiedBy fnVal →
          (fnVal.apply argVal).isSafe (ExeTyp.mk result env).isSemanticallySatisfiedBy))

/-- Reflexivity of semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `sStp_Refl` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeReflexive : Prop :=
  ∀ {serial} {ctx} {typ : Typ serial},
    typ.isSemanticSubtype ctx typ

/-- Transitivity of semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `sStp_Trans` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeTransitive : Prop :=
  ∀ {serial} {ctx} {source : Typ serial} {mid target},
    source.isSemanticSubtype ctx mid → mid.isSemanticSubtype ctx target → source.isSemanticSubtype ctx target

/-- Top-type upper bound in semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `sStp_Top` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeTop : Prop :=
  ∀ {serial} {ctx} {typ : Typ serial},
    typ.isSemanticSubtype ctx .TTop

/-- Bottom-type lower bound in semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `sBot_Stp` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeBottom : Prop :=
  ∀ {serial} {ctx} {typ : Typ serial},
    isSemanticSubtype .TBot ctx typ

/-- Left projection of intersection types in semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `sAnd1_Stp` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeAndLeft : Prop :=
  ∀ {serial} {ctx} {leftTyp rightTyp : Typ serial},
    isSemanticSubtype (.TAnd leftTyp rightTyp) ctx leftTyp

/-- Right projection of intersection types in semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `sAnd2_Stp` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeAndRight : Prop :=
  ∀ {serial} {ctx} {leftTyp rightTyp : Typ serial},
    isSemanticSubtype (.TAnd leftTyp rightTyp) ctx rightTyp

/-- Introduction of intersection types in semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `sStp_And` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeAndIntroduction : Prop :=
  ∀ {serial} {ctx} {source : Typ serial} {leftTyp rightTyp},
    source.isSemanticSubtype ctx leftTyp → source.isSemanticSubtype ctx rightTyp →
      source.isSemanticSubtype ctx (.TAnd leftTyp rightTyp)

/-- Left injection into union types in semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `sStp_Or1` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeOrLeft : Prop :=
  ∀ {serial} {ctx} {leftTyp rightTyp : Typ serial},
    leftTyp.isSemanticSubtype ctx (.TOr leftTyp rightTyp)

/-- Right injection into union types in semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `sStp_Or2` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeOrRight : Prop :=
  ∀ {serial} {ctx} {leftTyp rightTyp : Typ serial},
    rightTyp.isSemanticSubtype ctx (.TOr leftTyp rightTyp)

/-- Elimination of union types in semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `sOr_Stp` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeOrElimination : Prop :=
  ∀ {serial} {ctx} {leftTyp rightTyp : Typ serial} {target},
    leftTyp.isSemanticSubtype ctx target → rightTyp.isSemanticSubtype ctx target →
      isSemanticSubtype (.TOr leftTyp rightTyp) ctx target

/-- Tightens an intersection of two type-member bounds by joining lower bounds and meeting upper bounds[^dot-iris].

[^dot-iris]: Generalizes `sAnd_Typ_Stp_Distr` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeAndMemberTighten : Prop :=
  ∀ {serial} {ctx} {lower₁ lower₂ upper₁ upper₂ : Typ serial},
    isSemanticSubtype (.TAnd (.TOnlyMember lower₁ upper₁) (.TOnlyMember lower₂ upper₂)) ctx
      (.TOnlyMember (.TOr lower₁ lower₂) (.TAnd upper₁ upper₂))

/-- Variance rule for type-member bounds in semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `sTyp_Stp_Typ` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeMember : Prop :=
  ∀ {serial} {ctx} {lower₁ lower₂ upper₁ upper₂ : Typ serial},
    lower₂.isSemanticSubtype ctx lower₁ → upper₁.isSemanticSubtype ctx upper₂ →
      isSemanticSubtype (.TOnlyMember lower₁ upper₁) ctx (.TOnlyMember lower₂ upper₂)

/-- Contravariant/covariant subtyping rule for dependent function types[^dot-iris].

[^dot-iris]: Corresponds to `sAll_Stp_All` / `All_Stp_All` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeFunction : Prop :=
  ∀ {serial} {ctx} {input₁} {input₂ : Typ serial} {output₁ output₂ : Binded serial .typ},
    input₂.isSemanticSubtype ctx input₁ →
      isSemanticSubtype (output₁.apply .only) (ctx.extend input₂) (output₂.apply .only) →
      isSemanticSubtype (.TFn input₁ output₁) ctx (.TFn input₂ output₂)

/-- Semantic compatibility lemma introducing a type selection from its declared lower bound[^dot-iris].

[^dot-iris]: Corresponds to `sStp_Sel` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeSelectionLower : Prop :=
  ∀ {serial} {ctx} {lowerTyp : Typ serial} {upperTyp} {path : Pure serial},
    path.isSemanticallyTyped ctx (.TOnlyMember lowerTyp upperTyp) →
      lowerTyp.isSemanticSubtype ctx (.TOnlySelection path)

/-- Semantic compatibility lemma eliminating a type selection to its guarded upper bound `TLater upperTyp`[^dot-iris].

[^dot-iris]: Corresponds to `sSel_Stp` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeSelectionUpper : Prop :=
  ∀ {serial} {ctx} {lowerTyp upperTyp} {path : Pure serial},
    path.isSemanticallyTyped ctx (.TOnlyMember lowerTyp upperTyp) →
      isSemanticSubtype (.TOnlySelection path) ctx (.TLater upperTyp)

/-- Semantic compatibility lemma for dependent function calls with a stable pure argument[^dot-iris].

[^dot-iris]: Corresponds to `sT_All_E_p` / `T_All_E_p` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/path_repl_lr.v`). -/
def semanticCallPure : Prop :=
  ∀ {serial} {ctx} {input result} {output : Binded serial .typ} {path : Pure serial},
    path.isSemanticallyTyped ctx input → output.instantiatesTo path result →
      hasSemanticCallResult (.TFn input output) ctx (.pure path) result

/-- Semantic compatibility lemma for dependent function calls with an impure argument via avoidance: widens under the
actual argument type, reversing the order in negative positions[^dot-iris].

[^dot-iris]: Analogous to `sT_All_E` / `T_All_E` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/binding_lr.v`). -/
def semanticCallAvoid : Prop :=
  ∀ {serial} {ctx} {input} {argTyp result : Typ serial} {output : Binded serial .typ} {arg : Trm serial}
      {wide : Typ (serial + 1)},
    arg.isSemanticallyTyped ctx argTyp → argTyp.isSemanticSubtype ctx input →
      isSemanticSubtype (output.apply .only) (ctx.extend argTyp) wide → result.weakensTo wide →
      hasSemanticCallResult (.TFn input output) ctx arg result

/-- Semantic compatibility lemma for call-site subsumption, projecting a single applicable intersection branch,
including inside a union. -/
def semanticCallSubsumption : Prop :=
  ∀ {serial} {ctx} {source : Typ serial} {target result arg},
    source.isSemanticSubtype ctx target → target.hasSemanticCallResult ctx arg result →
      source.hasSemanticCallResult ctx arg result

/-- Semantic compatibility lemma combining call results across an intersection callee. -/
def semanticCallAnd : Prop :=
  ∀ {serial} {ctx} {result₁ result₂ callee₁ callee₂ : Typ serial} {arg},
    callee₁.hasSemanticCallResult ctx arg result₁ → callee₂.hasSemanticCallResult ctx arg result₂ →
      hasSemanticCallResult (.TAnd callee₁ callee₂) ctx arg (.TAnd result₁ result₂)

/-- Semantic compatibility lemma combining call results across a union callee. -/
def semanticCallOr : Prop :=
  ∀ {serial} {ctx} {result₁ result₂ callee₁ callee₂ : Typ serial} {arg},
    callee₁.hasSemanticCallResult ctx arg result₁ → callee₂.hasSemanticCallResult ctx arg result₂ →
      hasSemanticCallResult (.TOr callee₁ callee₂) ctx arg (.TOr result₁ result₂)

end Typ

namespace Trm

/-- Semantic compatibility lemma for term subsumption[^dot-iris].

[^dot-iris]: Corresponds to `sT_Sub` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/binding_lr.v`). -/
def semanticTypingSubsumption : Prop :=
  ∀ {serial} {ctx} {source : Typ serial} {target} {term : Trm serial},
    term.isSemanticallyTyped ctx source → source.isSemanticSubtype ctx target → term.isSemanticallyTyped ctx target

/-- Semantic compatibility lemma lifting a semantically well-typed pure path to a term[^dot-iris].

[^dot-iris]: Corresponds to `suT_Path` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/lr/sem_unstamped_typing.v`). -/
def semanticTypingPure : Prop :=
  ∀ {serial} {ctx} {typ} {path : Pure serial},
    path.isSemanticallyTyped ctx typ → isSemanticallyTyped (.pure path) ctx typ

/-- Semantic compatibility lemma eliminating `TLater` via one evaluation step of `skip`[^dot-iris].

[^dot-iris]: Corresponds to `sT_Skip` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/binding_lr.v`). -/
def semanticTypingSkip : Prop :=
  ∀ {serial} {ctx} {typ} {term : Trm serial},
    term.isSemanticallyTyped ctx (.TLater typ) → isSemanticallyTyped (.skip term) ctx typ

/-- Semantic compatibility lemma combining a semantically typed callee with a semantic call result[^dot-iris].

[^dot-iris]: Analogous to `sT_All_E` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/binding_lr.v`). -/
def semanticTypingApply : Prop :=
  ∀ {serial} {ctx} {callee : Typ serial} {result arg} {fn : Trm serial},
    fn.isSemanticallyTyped ctx callee → callee.hasSemanticCallResult ctx arg result →
      isSemanticallyTyped (.apply fn arg) ctx result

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
