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
  | reflexive {typ : Typ serial} : typ.isSubtype ctx typ
  | transitive {source mid : Typ serial} (left : source.isSubtype ctx mid) (right : mid.isSubtype ctx target) :
      source.isSubtype ctx target

  | top {typ : Typ serial} : typ.isSubtype ctx .TTop
  | bottom : Typ.isSubtype .TBot ctx typ

  | andLeft : Typ.isSubtype (.TAnd leftTyp rightTyp) ctx leftTyp
  | andRight : Typ.isSubtype (.TAnd leftTyp rightTyp) ctx rightTyp
  | andIntroduction {source : Typ serial} (left : source.isSubtype ctx leftTyp)
      (right : source.isSubtype ctx rightTyp) : source.isSubtype ctx (.TAnd leftTyp rightTyp)

  | orLeft {leftTyp : Typ serial} : leftTyp.isSubtype ctx (.TOr leftTyp rightTyp)
  | orRight {rightTyp : Typ serial} : rightTyp.isSubtype ctx (.TOr leftTyp rightTyp)
  | orElimination {leftTyp rightTyp : Typ serial} (left : leftTyp.isSubtype ctx target)
      (right : rightTyp.isSubtype ctx target) : Typ.isSubtype (.TOr leftTyp rightTyp) ctx target

  | member {lower₂ upper₁ : Typ serial} (lower : lower₂.isSubtype ctx lower₁) (upper : upper₁.isSubtype ctx upper₂) :
      Typ.isSubtype (.TOnlyMember lower₁ upper₁) ctx (.TOnlyMember lower₂ upper₂)
  | tighten {lower₁ lower₂ upper₁ upper₂ : Typ serial} :
      Typ.isSubtype (.TAnd (.TOnlyMember lower₁ upper₁) (.TOnlyMember lower₂ upper₂)) ctx
        (.TOnlyMember (.TOr lower₁ lower₂) (.TAnd upper₁ upper₂))

  | function {input₂ : Typ serial} {output₁ output₂ : Binded serial .typ} (domain : input₂.isSubtype ctx input₁)
      (codomain : Typ.isSubtype (output₁.apply .only) (ctx.extend input₂) (output₂.apply .only)) :
      Typ.isSubtype (.TFn input₁ output₁) ctx (.TFn input₂ output₂)

  | selectionLower {path : Pure serial} {lower : Typ serial} (pathTyped : path.isTyped ctx (.TOnlyMember lower upper)) :
      lower.isSubtype ctx (.TOnlySelection path)
  | selectionUpper {path : Pure serial} (pathTyped : path.isTyped ctx (.TOnlyMember lower upper)) :
      Typ.isSubtype (.TOnlySelection path) ctx (.TLater upper)

/-- Declarative pure-path typing judgment: `path.isTyped ctx typ` reads a stable path's type. An ordinary function
contributes only its declared signature here, even as a call argument; `Trm.isTyped.pure` checks the body.
`def keep(p: { type Type })(x: p.Type): p.Type = x`[^dot-iris]

[^dot-iris]: Corresponds to `path_typed` (`Γ t⊢ₚ p : T , i`) in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/typing/subtyping.v`). -/
inductive Pure.isTyped : {serial : Nat} → (path : Pure serial) → (ctx : Ctx) → (typ : Typ serial) → Prop where
  | variable {path : Pure serial} (hasVar : ctx.hasVariable path typ) : path.isTyped ctx typ
  | literal (repr : String) : Pure.isTyped (.val (.lit repr)) ctx .TLit

  | function : Pure.isTyped (.val (.fn input output body)) ctx (.TFn input output)
  | primitiveFunction {output : Binded serial .typ} {op} (sound : output.isSatisfiedByPrimitive ctx op) :
      Pure.isTyped (.val (.fnPrimitive output op)) ctx (.TFn .TLit output)

  | onlyTypeDefinition : Pure.isTyped (.val (.onlyTypeDef typ)) ctx (.TOnlyMember typ typ)

  | subsumption {path : Pure serial} {source : Typ serial} (pathTyped : path.isTyped ctx source)
      (sub : source.isSubtype ctx target) : path.isTyped ctx target

end

mutual

/-- Declarative call-site typing judgment: `callee.hasCallResult ctx arg result` assigns result type `result` to a call
on a callee of type `callee` with argument `arg`, supporting dependent instantiation, avoidance, and intersection/union
overloads without collapsing function intersections.
`def call[A, R](f: A => R, a: A): R = f(a)` -/
inductive Typ.hasCallResult :
    {serial : Nat} → (callee : Typ serial) → (ctx : Ctx) → (arg : Trm serial) → (result : Typ serial) → Prop where
  | pure {output : Binded serial .typ} (argTyped : Trm.isTyped (.pure path) ctx input)
      (inst : output.instantiatesTo path result) :
      Typ.hasCallResult (.TFn input output) ctx (.pure path) result
  | avoid {arg : Trm serial} {argTyp result : Typ serial} {wide : Typ (serial + 1)}
      (argTyped : arg.isTyped ctx argTyp) (domain : argTyp.isSubtype ctx input)
      (avoid : Typ.isSubtype (output.apply .only) (ctx.extend argTyp) wide) (fresh : result.weakensTo wide) :
      Typ.hasCallResult (.TFn input output) ctx arg result

  | subsumption {source target : Typ serial} (sub : source.isSubtype ctx target)
      (call : target.hasCallResult ctx arg result) : source.hasCallResult ctx arg result

  | and {callee₁ callee₂ : Typ serial} (left : callee₁.hasCallResult ctx arg result₁)
      (right : callee₂.hasCallResult ctx arg result₂) :
      Typ.hasCallResult (.TAnd callee₁ callee₂) ctx arg (.TAnd result₁ result₂)
  | or {callee₁ callee₂ : Typ serial} (left : callee₁.hasCallResult ctx arg result₁)
      (right : callee₂.hasCallResult ctx arg result₂) :
      Typ.hasCallResult (.TOr callee₁ callee₂) ctx arg (.TOr result₁ result₂)

/-- Declarative term-typing judgment: `term.isTyped ctx typ` derives type `typ` for term `term` in context `ctx`.
`val result: Int = ((x: Int) => x)(42)`[^dot-iris]

[^dot-iris]: Corresponds to `typed` (`Γ t⊢ₜ e : T`) in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/typing/typing.v`). -/
inductive Trm.isTyped : {serial : Nat} → (term : Trm serial) → (ctx : Ctx) → (typ : Typ serial) → Prop where
  | pure {path : Pure serial} (pathTyped : path.isTyped ctx typ)
      (check : ∀ {input output body} (_isFn : path = .val (.fn input output body)),
        Trm.isTyped (body.apply .only) (ctx.extend input) (output.apply .only)) :
      Trm.isTyped (.pure path) ctx typ
  | apply {fn : Trm serial} {callee : Typ serial} (fnTyped : fn.isTyped ctx callee)
      (call : callee.hasCallResult ctx arg result) : Trm.isTyped (.apply fn arg) ctx result

  | skip {term : Trm serial} (termTyped : term.isTyped ctx (.TLater typ)) : Trm.isTyped (.skip term) ctx typ
  | subsumption {term : Trm serial} {source : Typ serial} (termTyped : term.isTyped ctx source)
      (sub : source.isSubtype ctx target) : term.isTyped ctx target

end

/-- Fundamental subtyping conjecture: every declarative subtyping derivation implies semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `fundamental_subtype` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/fundamental.v`). -/
def Typ.fundamentalSubtyping : Prop :=
  ∀ {serial} {ctx} {source : Typ serial} {target}, source.isSubtype ctx target → source.isSemanticSubtype ctx target

namespace Trm

/-- Fundamental typing conjecture: every declaratively well-typed term is semantically well-typed[^dot-iris].

[^dot-iris]: Corresponds to `fundamental_typed` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/fundamental.v`). -/
def fundamentalSoundness : Prop :=
  ∀ {serial} {ctx} {term : Trm serial} {typ}, term.isTyped ctx typ → term.isSemanticallyTyped ctx typ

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
