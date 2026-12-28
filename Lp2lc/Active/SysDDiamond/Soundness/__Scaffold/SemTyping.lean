import Batteries.Tactic.OpenPrivate

import «Lp2lc».Active.SysDDiamond.Soundness.Proof.Conjecture

namespace Lp2lc.Active.SysDDiamond

open private Pure.isSemanticallyTyped isDisjunctivelyTyped aboveFunction hasSemanticCallResult
  from «Lp2lc».Active.SysDDiamond.Soundness.Proof.Conjecture

namespace Pure

/-- Semantic compatibility lemma for variable lookup in a typing context[^dot-iris].

[^dot-iris]: Corresponds to `sP_Var` / `P_Var` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/binding_lr.v`). -/
def semanticTypingVariable : Prop :=
  ∀ {serial} {path : Pure serial} {typ},
    typ.hasVariable path → isDisjunctivelyTyped path typ

/-- A checked path inhabits its own singleton type. -/
def semanticTypingSingleton : Prop :=
  ∀ {serial} {path typ},
    Pure.isSemanticallyTyped path typ → isDisjunctivelyTyped path ⟨serial, .TSingleton path, typ.captured⟩

/-- Semantic compatibility lemma for pure-path subsumption[^dot-iris].

[^dot-iris]: Corresponds to `sP_Sub` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/path_repl_lr.v`). -/
def semanticTypingSubsumption : Prop :=
  ∀ {serial} {path : Pure serial} {source target},
    Pure.isSemanticallyTyped path source → source.isSemanticSubtype target → Pure.isSemanticallyTyped path target

/-- Subsumption preserves the disjunctive path judgment using both subtyping relations[^dot-iris].

[^dot-iris]: Corresponds to `sP_Sub` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/path_repl_lr.v`). -/
def disjunctiveTypingSubsumption : Prop :=
  ∀ {serial} {path : Pure serial} {source target},
    isDisjunctivelyTyped path source → source ≤ target → source.isSemanticSubtype target →
      isDisjunctivelyTyped path target

/-- Checking a function literal's body turns disjunctive path typing into semantic typing[^dot-iris].

[^dot-iris]: Corresponds to `sT_All_I` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/binding_lr.v`). -/
def semanticTypingCheckedBody : Prop :=
  ∀ {serial} {path typ},
    isDisjunctivelyTyped path typ →
      (∀ {input output body},
        path = .val (.fn input output body) →
          Trm.isSemanticallyTyped (body.apply .only) ⟨serial + 1, output.apply .only, typ.captured.extend input⟩) →
      Pure.isSemanticallyTyped path typ

/-- A type that cannot be a function supertype rules out the unchecked function branch. -/
def semanticTypingBelowFunction : Prop :=
  ∀ {serial} {path : Pure serial} {typ},
    isDisjunctivelyTyped path typ → ¬ aboveFunction typ.value → Pure.isSemanticallyTyped path typ

/-- Semantic compatibility of primitive functions satisfying their dependent output type[^dot-iris].

[^dot-iris]: Analogous to `un_op_semtype` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/prims_lr.v`). -/
def semanticTypingPrimitiveFunction : Prop :=
  ∀ {serial} {ctx} {output : Binded serial .typ} {op},
    output.isSatisfiedByPrimitive ctx op →
      Pure.isSemanticallyTyped (.val (.fnPrimitive output op)) ⟨serial, .TFn .TLit output, ctx⟩

/-- Semantic compatibility lemma for singleton type-member definitions[^dot-iris].

[^dot-iris]: Analogous to `sD_Typ_Abs` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/defs_lr.v`). -/
def semanticTypingOnlyTypeDefinition : Prop :=
  ∀ {serial} {ctx typ},
    isDisjunctivelyTyped (.val (.onlyTypeDef typ)) ⟨serial, .TOnlyMember typ typ, ctx⟩

end Pure

namespace CompilerTyp

/-- Reflexivity of semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `sStp_Refl` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeReflexive : Prop :=
  ∀ (typ : CompilerTyp),
    typ.isSemanticSubtype typ

/-- Transitivity of semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `sStp_Trans` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeTransitive : Prop :=
  ∀ {source : CompilerTyp} {middle target},
    source.isSemanticSubtype middle → middle.isSemanticSubtype target → source.isSemanticSubtype target

/-- Introduction of intersection types in semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `sStp_And` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeAndIntroduction : Prop :=
  ∀ {source : CompilerTyp} {leftTyp rightTyp},
    source.isSemanticSubtype { source with value := leftTyp } →
      source.isSemanticSubtype { source with value := rightTyp } →
      source.isSemanticSubtype { source with value := .TAnd leftTyp rightTyp }

/-- Elimination of union types in semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `sOr_Stp` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeOrElimination : Prop :=
  ∀ {target : CompilerTyp} {leftTyp rightTyp},
    { target with value := leftTyp }.isSemanticSubtype target →
      { target with value := rightTyp }.isSemanticSubtype target →
      { target with value := .TOr leftTyp rightTyp }.isSemanticSubtype target

/-- Tightens an intersection of two type-member bounds by joining lower bounds and meeting upper bounds[^dot-iris].

[^dot-iris]: Generalizes `sAnd_Typ_Stp_Distr` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeAndMemberTighten : Prop :=
  ∀ {serial} {ctx lower₁ upper₁ lower₂ upper₂},
    (⟨serial, .TAnd (.TOnlyMember lower₁ upper₁) (.TOnlyMember lower₂ upper₂), ctx⟩ : CompilerTyp).isSemanticSubtype
      ⟨serial, .TOnlyMember (.TOr lower₁ lower₂) (.TAnd upper₁ upper₂), ctx⟩

/-- Variance rule for type-member bounds in semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `sTyp_Stp_Typ` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeMember : Prop :=
  ∀ {serial} {ctx lower₁ lower₂ upper₁ upper₂},
    (⟨serial, lower₂, ctx⟩ : CompilerTyp).isSemanticSubtype ⟨serial, lower₁, ctx⟩ →
      (⟨serial, upper₁, ctx⟩ : CompilerTyp).isSemanticSubtype ⟨serial, upper₂, ctx⟩ →
      (⟨serial, .TOnlyMember lower₁ upper₁, ctx⟩ : CompilerTyp).isSemanticSubtype
        ⟨serial, .TOnlyMember lower₂ upper₂, ctx⟩

/-- Contravariant/covariant subtyping rule for dependent function types[^dot-iris].

[^dot-iris]: Corresponds to `sAll_Stp_All` / `All_Stp_All` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeFunction : Prop :=
  ∀ {serial} {ctx input₁ input₂ output₁ output₂},
    (⟨serial, input₂, ctx⟩ : CompilerTyp).isSemanticSubtype ⟨serial, input₁, ctx⟩ →
      (⟨serial + 1, output₁.apply .only, ctx.extend input₂⟩ : CompilerTyp).isSemanticSubtype
        ⟨serial + 1, output₂.apply .only, ctx.extend input₂⟩ →
      (⟨serial, .TFn input₁ output₁, ctx⟩ : CompilerTyp).isSemanticSubtype ⟨serial, .TFn input₂ output₂, ctx⟩

/-- Semantic compatibility lemma introducing a type selection from its declared lower bound[^dot-iris].

[^dot-iris]: Corresponds to `sStp_Sel` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeSelectionLower : Prop :=
  ∀ {serial} {lowerTyp upperTyp ctx path},
    isDisjunctivelyTyped path ⟨serial, .TOnlyMember lowerTyp upperTyp, ctx⟩ →
      (⟨serial, lowerTyp, ctx⟩ : CompilerTyp).isSemanticSubtype ⟨serial, .TOnlySelection path, ctx⟩

/-- Semantic compatibility lemma eliminating a type selection to its guarded upper bound `TLater upperTyp`[^dot-iris].

[^dot-iris]: Corresponds to `sSel_Stp` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/dsub_lr.v`). -/
def semanticSubtypeSelectionUpper : Prop :=
  ∀ {serial} {lowerTyp upperTyp ctx path},
    isDisjunctivelyTyped path ⟨serial, .TOnlyMember lowerTyp upperTyp, ctx⟩ →
      (⟨serial, .TOnlySelection path, ctx⟩ : CompilerTyp).isSemanticSubtype ⟨serial, .TLater upperTyp, ctx⟩

/-- Two paths with the same singleton type select the same type member. -/
def semanticSubtypeSelectionAlias : Prop :=
  ∀ {serial} {lower upper ctx first second anchor},
    Pure.isSemanticallyTyped anchor ⟨serial, .TOnlyMember lower upper, ctx⟩ →
      isDisjunctivelyTyped first ⟨serial, .TSingleton anchor, ctx⟩ →
      isDisjunctivelyTyped second ⟨serial, .TSingleton anchor, ctx⟩ →
      (⟨serial, .TOnlySelection first, ctx⟩ : CompilerTyp).isSemanticSubtype ⟨serial, .TOnlySelection second, ctx⟩

/-- A singleton is a subtype of every type satisfied by its checked path. -/
def semanticSubtypeSingleton : Prop :=
  ∀ {serial} {path target},
    Pure.isSemanticallyTyped path target →
      (⟨serial, .TSingleton path, target.captured⟩ : CompilerTyp).isSemanticSubtype target

/-- Semantic compatibility lemma for dependent function calls with a stable pure argument[^dot-iris].

[^dot-iris]: Corresponds to `sT_All_E_p` / `T_All_E_p` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/path_repl_lr.v`). -/
def semanticCallPure : Prop :=
  ∀ {serial} {input} {output : Binded serial .typ} {ctx path result},
    Pure.isSemanticallyTyped path ⟨serial, input, ctx⟩ → output.instantiatesTo path result →
      hasSemanticCallResult ⟨serial, .TFn input output, ctx⟩ (.pure path) ⟨serial, result, ctx⟩

/-- Semantic compatibility lemma for dependent function calls with an impure argument via avoidance: widens under the
actual argument type, reversing the order in negative positions[^dot-iris].

[^dot-iris]: Analogous to `sT_All_E` / `T_All_E` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/semtyp_lemmas/binding_lr.v`). -/
def semanticCallAvoid : Prop :=
  ∀ {serial} {input} {output : Binded serial .typ} {ctx} {arg : Trm serial} {argTyp result wide},
    arg.isSemanticallyTyped ⟨serial, argTyp, ctx⟩ →
      (⟨serial, argTyp, ctx⟩ : CompilerTyp).isSemanticSubtype ⟨serial, input, ctx⟩ →
      (⟨serial + 1, output.apply .only, ctx.extend argTyp⟩ : CompilerTyp).isSemanticSubtype
        ⟨serial + 1, wide, ctx.extend argTyp⟩ →
      result.weakensTo wide →
      hasSemanticCallResult ⟨serial, .TFn input output, ctx⟩ arg ⟨serial, result, ctx⟩

/-- Semantic compatibility lemma for call-site subsumption, projecting a single applicable intersection branch,
including inside a union. -/
def semanticCallSubsumption : Prop :=
  ∀ {serial} {arg : Trm serial} {source target result},
    source.isSemanticSubtype target → hasSemanticCallResult target arg result →
      hasSemanticCallResult source arg result

/-- Semantic compatibility lemma combining call results across an intersection callee. -/
def semanticCallAnd : Prop :=
  ∀ {serial} {arg : Trm serial} {callee₁ callee₂ result₁ result₂ ctx},
    hasSemanticCallResult ⟨serial, callee₁, ctx⟩ arg ⟨serial, result₁, ctx⟩ →
      hasSemanticCallResult ⟨serial, callee₂, ctx⟩ arg ⟨serial, result₂, ctx⟩ →
      hasSemanticCallResult ⟨serial, .TAnd callee₁ callee₂, ctx⟩ arg ⟨serial, .TAnd result₁ result₂, ctx⟩

/-- Semantic compatibility lemma combining call results across a union callee. -/
def semanticCallOr : Prop :=
  ∀ {serial} {arg : Trm serial} {callee₁ callee₂ result₁ result₂ ctx},
    hasSemanticCallResult ⟨serial, callee₁, ctx⟩ arg ⟨serial, result₁, ctx⟩ →
      hasSemanticCallResult ⟨serial, callee₂, ctx⟩ arg ⟨serial, result₂, ctx⟩ →
      hasSemanticCallResult ⟨serial, .TOr callee₁ callee₂, ctx⟩ arg ⟨serial, .TOr result₁ result₂, ctx⟩

end CompilerTyp

namespace Trm

/-- Semantic compatibility lemma for term subsumption[^dot-iris].

[^dot-iris]: Corresponds to `sT_Sub` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/binding_lr.v`). -/
def semanticTypingSubsumption : Prop :=
  ∀ {serial} {term : Trm serial} {source target},
    term.isSemanticallyTyped source → source.isSemanticSubtype target → term.isSemanticallyTyped target

/-- Semantic compatibility lemma lifting a semantically well-typed pure path to a term[^dot-iris].

[^dot-iris]: Corresponds to `suT_Path` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/lr/sem_unstamped_typing.v`). -/
def semanticTypingPure : Prop :=
  ∀ {serial} {path : Pure serial} {typ},
    Pure.isSemanticallyTyped path typ → isSemanticallyTyped (.pure path) typ

/-- Semantic compatibility lemma eliminating `TLater` via one evaluation step of `skip`[^dot-iris].

[^dot-iris]: Corresponds to `sT_Skip` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/binding_lr.v`). -/
def semanticTypingSkip : Prop :=
  ∀ {serial} {term : Trm serial} {typ ctx},
    term.isSemanticallyTyped ⟨serial, .TLater typ, ctx⟩ → isSemanticallyTyped (.skip term) ⟨serial, typ, ctx⟩

/-- Semantic compatibility lemma combining a semantically typed callee with a semantic call result[^dot-iris].

[^dot-iris]: Analogous to `sT_All_E` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/semtyp_lemmas/binding_lr.v`). -/
def semanticTypingApply : Prop :=
  ∀ {serial} {fn : Trm serial} {arg callee result},
    fn.isSemanticallyTyped callee → hasSemanticCallResult callee arg result →
      isSemanticallyTyped (.apply fn arg) result

end Trm

end Lp2lc.Active.SysDDiamond
