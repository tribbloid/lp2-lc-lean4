import «Lp2lc».Active.SysDDiamond.Soundness.SemTyping

/-!
Closed judgments use serial zero and empty bindings. A closure retains its definition
environment, including the free references of a stored type. The declarative rules take
weakening and stable substitution as semantic side conditions.

The examples in `Tests/Example/Conjecture.scala` illustrate the rules in Scala. Scala checks
a primitive's function type. Here `Binded.isSatisfiedByPrimitive` also requires the primitive to
satisfy its declared result type for every literal argument. Scala uses a selected type's upper
bound `upper` directly. Here `Typ.isSubtype.selectionUpper` yields `TLater upper`, and
`Trm.isTyped.skip` spends one evaluation step to remove that guard.
-/

namespace Lp2lc.Active.SysDDiamond

mutual

/-- Declarative subtyping judgment: `source.isSubtype ctx target` means that a value of type `source` can be used at
type `target` in context `ctx`[^dot-iris].

[^dot-iris]: Corresponds to `subtype` (`Γ t⊢ₜ T1 <:[ i ] T2`) in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/typing/subtyping.v`). -/
inductive Typ.isSubtype : {serial : Nat} → (source : Typ serial) → (ctx : Ctx) → (target : Typ serial) → Prop where
  | reflexive : Typ.isSubtype typ ctx typ
  | transitive (left : Typ.isSubtype source ctx mid) (right : Typ.isSubtype mid ctx target) :
      Typ.isSubtype source ctx target

  | top : Typ.isSubtype typ ctx .TTop
  | bottom : Typ.isSubtype .TBot ctx typ

  | andLeft : Typ.isSubtype (.TAnd leftTyp rightTyp) ctx leftTyp
  | andRight : Typ.isSubtype (.TAnd leftTyp rightTyp) ctx rightTyp
  | andIntroduction (left : Typ.isSubtype source ctx leftTyp) (right : Typ.isSubtype source ctx rightTyp) :
      Typ.isSubtype source ctx (.TAnd leftTyp rightTyp)

  | orLeft : Typ.isSubtype leftTyp ctx (.TOr leftTyp rightTyp)
  | orRight : Typ.isSubtype rightTyp ctx (.TOr leftTyp rightTyp)
  | orElimination (left : Typ.isSubtype leftTyp ctx target) (right : Typ.isSubtype rightTyp ctx target) :
      Typ.isSubtype (.TOr leftTyp rightTyp) ctx target

  | member (lower : Typ.isSubtype lower₂ ctx lower₁) (upper : Typ.isSubtype upper₁ ctx upper₂) :
      Typ.isSubtype (.TOnlyMember lower₁ upper₁) ctx (.TOnlyMember lower₂ upper₂)
  | tighten {lower₁ lower₂ upper₁ upper₂ : Typ serial} :
      Typ.isSubtype (.TAnd (.TOnlyMember lower₁ upper₁) (.TOnlyMember lower₂ upper₂)) ctx
        (.TOnlyMember (.TOr lower₁ lower₂) (.TAnd upper₁ upper₂))

  | function {output₁ output₂ : Binded serial .typ} (domain : Typ.isSubtype input₂ ctx input₁)
      (codomain : Typ.isSubtype (output₁.apply .only) (ctx.extend input₂) (output₂.apply .only)) :
      Typ.isSubtype (.TFn input₁ output₁) ctx (.TFn input₂ output₂)

  | selectionLower (pathTyped : Pure.isTyped path ctx (.TOnlyMember lower upper)) :
      Typ.isSubtype lower ctx (.TOnlySelection path)
  | selectionUpper (pathTyped : Pure.isTyped path ctx (.TOnlyMember lower upper)) :
      Typ.isSubtype (.TOnlySelection path) ctx (.TLater upper)

/-- Declarative pure-path typing judgment: `path.isTyped ctx typ` reads a stable path's type. An ordinary function
contributes only its declared signature here, even as a call argument; `Trm.isTyped.pure` checks the body.
`def keep(p: { type Type })(x: p.Type): p.Type = x`[^dot-iris]

[^dot-iris]: Corresponds to `path_typed` (`Γ t⊢ₚ p : T , i`) in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/typing/subtyping.v`). -/
inductive Pure.isTyped : {serial : Nat} → (path : Pure serial) → (ctx : Ctx) → (typ : Typ serial) → Prop where
  | variable (hasVar : Ctx.hasVariable ctx path typ) : Pure.isTyped path ctx typ
  | literal (repr : String) : Pure.isTyped (.val (.lit repr)) ctx .TLit

  | function : Pure.isTyped (.val (.fn input output body)) ctx (.TFn input output)
  | primitiveFunction {op} (sound : Binded.isSatisfiedByPrimitive output ctx op) :
      Pure.isTyped (.val (.fnPrimitive output op)) ctx (.TFn .TLit output)

  | onlyTypeDefinition : Pure.isTyped (.val (.onlyTypeDef typ)) ctx (.TOnlyMember typ typ)

  | subsumption (pathTyped : Pure.isTyped path ctx source) (sub : Typ.isSubtype source ctx target) :
      Pure.isTyped path ctx target

end

mutual

/-- Declarative call-site typing judgment: `callee.hasCallResult ctx arg result` assigns result type `result` to a call
on a callee of type `callee` with argument `arg`, supporting dependent instantiation, avoidance, and intersection/union
overloads without collapsing function intersections.
`def call[A, R](f: A => R, a: A): R = f(a)` -/
inductive Typ.hasCallResult :
    {serial : Nat} → (callee : Typ serial) → (ctx : Ctx) → (arg : Trm serial) → (result : Typ serial) → Prop where
  | pure (argTyped : Trm.isTyped (.pure path) ctx input) (inst : Binded.instantiatesTo output path result) :
      Typ.hasCallResult (.TFn input output) ctx (.pure path) result
  | avoid {wide : Typ (serial + 1)} (argTyped : Trm.isTyped arg ctx argTyp) (domain : Typ.isSubtype argTyp ctx input)
      (avoid : Typ.isSubtype (output.apply .only) (ctx.extend argTyp) wide) (fresh : Typ.weakensTo result wide) :
      Typ.hasCallResult (.TFn input output) ctx arg result

  | subsumption (sub : Typ.isSubtype source ctx target) (call : Typ.hasCallResult target ctx arg result) :
      Typ.hasCallResult source ctx arg result

  | and (left : Typ.hasCallResult callee₁ ctx arg result₁) (right : Typ.hasCallResult callee₂ ctx arg result₂) :
      Typ.hasCallResult (.TAnd callee₁ callee₂) ctx arg (.TAnd result₁ result₂)
  | or (left : Typ.hasCallResult callee₁ ctx arg result₁) (right : Typ.hasCallResult callee₂ ctx arg result₂) :
      Typ.hasCallResult (.TOr callee₁ callee₂) ctx arg (.TOr result₁ result₂)

/-- Declarative term-typing judgment: `term.isTyped ctx typ` derives type `typ` for term `term` in context `ctx`.
`val result: Int = ((x: Int) => x)(42)`[^dot-iris]

[^dot-iris]: Corresponds to `typed` (`Γ t⊢ₜ e : T`) in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/typing/typing.v`). -/
inductive Trm.isTyped : {serial : Nat} → (term : Trm serial) → (ctx : Ctx) → (typ : Typ serial) → Prop where
  | pure (pathTyped : Pure.isTyped path ctx typ)
      (check : ∀ {input output body} (_isFn : path = .val (.fn input output body)),
        Trm.isTyped (body.apply .only) (ctx.extend input) (output.apply .only)) :
      Trm.isTyped (.pure path) ctx typ
  | apply (fnTyped : Trm.isTyped fn ctx callee) (call : Typ.hasCallResult callee ctx arg result) :
      Trm.isTyped (.apply fn arg) ctx result

  | skip (termTyped : Trm.isTyped term ctx (.TLater typ)) : Trm.isTyped (.skip term) ctx typ
  | subsumption (termTyped : Trm.isTyped term ctx source) (sub : Typ.isSubtype source ctx target) :
      Trm.isTyped term ctx target

end

/-- Fundamental subtyping conjecture: every declarative subtyping derivation implies semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `fundamental_subtype` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/fundamental.v`). -/
def Typ.fundamentalSubtyping : Prop :=
  ∀ {serial} {ctx} {source : Typ serial} {target}, source.isSubtype ctx target → source.isSemanticSubtype ctx target

namespace Trm

/-- Fundamental typing conjecture: every declaratively well-typed term is semantically well-typed[^dot-iris].

[^dot-iris]: Corresponds to `fundamental_typed` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/fundamental.v`). -/
def fundamentalSoundness : Prop :=
  ∀ {serial} {ctx} {typ : Typ serial} {term}, isTyped term ctx typ → isSemanticallyTyped term ctx typ

/-- End-to-end type soundness conjecture: no closed well-typed term ever evaluates to stuck (`.yield none`) for any
fuel bound[^dot-iris].

[^dot-iris]: Corresponds to `type_soundness` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/fundamental.v`). -/
def typeSoundness : Prop :=
  ∀ {term : Trm} {typ : Typ}, term.isTyped .empty typ → ∀ fuel : Nat, term.evaluate .empty fuel ≠ .yield none

open Iris.BI in
/-- Strengthened value-soundness conjecture: whenever a closed well-typed term evaluates to a runtime value `val`,
`val` semantically satisfies `typ` in the empty environment[^dot-iris].

[^dot-iris]: Value-level strengthening of `type_soundness` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/fundamental.v`). -/
def valueSoundness : Prop :=
  ∀ {term : Trm} {typ : Typ} {val}, term.isTyped .empty typ → ∀ {fuel},
    term.evaluate .empty fuel = .yield (some val) → ⊢ typ.isSemanticallySatisfiedBy .empty val

end Trm

end Lp2lc.Active.SysDDiamond
