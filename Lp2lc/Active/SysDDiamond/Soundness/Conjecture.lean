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
inductive Typ.isSubtype : {serial : Nat} → (source : Typ serial) → (ctx : CompilerCtx) → (target : Typ serial) → Prop where
  | reflexive {typ : Typ _} : typ.isSubtype ctx typ
  | transitive {src mid : Typ _} (left : src.isSubtype ctx mid) (right : mid.isSubtype ctx dst) : src.isSubtype ctx dst

  | top {typ : Typ _} : typ.isSubtype ctx .TTop
  | bottom : Typ.isSubtype .TBot ctx typ

  | andLeft : Typ.isSubtype (.TAnd typ₁ typ₂) ctx typ₁
  | andRight : Typ.isSubtype (.TAnd typ₁ typ₂) ctx typ₂
  | andIntroduction {source : Typ _} (left : source.isSubtype ctx typ₁) (right : source.isSubtype ctx typ₂) :
      source.isSubtype ctx (.TAnd typ₁ typ₂)

  | orLeft {typ₁ : Typ _} : typ₁.isSubtype ctx (.TOr typ₁ typ₂)
  | orRight {typ₂ : Typ _} : typ₂.isSubtype ctx (.TOr typ₁ typ₂)
  | orElimination {typ₁ typ₂ : Typ _} (left : typ₁.isSubtype ctx target) (right : typ₂.isSubtype ctx target) :
      Typ.isSubtype (.TOr typ₁ typ₂) ctx target

  | member {lower₂ upper₁ : Typ _} (lower : lower₂.isSubtype ctx lower₁) (upper : upper₁.isSubtype ctx upper₂) :
      Typ.isSubtype (.TOnlyMember lower₁ upper₁) ctx (.TOnlyMember lower₂ upper₂)
  | tighten {lo₁ lo₂ hi₁ hi₂} : Typ.isSubtype (.TAnd (.TOnlyMember lo₁ hi₁) (.TOnlyMember lo₂ hi₂)) ctx
      (.TOnlyMember (.TOr lo₁ lo₂) (.TAnd hi₁ hi₂))

  | function {input₂ : Typ _} {output₁ output₂} (domain : input₂.isSubtype ctx input₁)
      (codomain : Typ.isSubtype (output₁.apply .only) (ctx.extend input₂) (output₂.apply .only)) :
      Typ.isSubtype (.TFn input₁ output₁) ctx (.TFn input₂ output₂)

  | selectionLower {path : Pure _} {lower : Typ _} (pathTyped : path.isTyped ctx (.TOnlyMember lower upper)) :
      lower.isSubtype ctx (.TOnlySelection path)
  | selectionUpper {path : Pure _} (pathTyped : path.isTyped ctx (.TOnlyMember lower upper)) :
      Typ.isSubtype (.TOnlySelection path) ctx (.TLater upper)
  /-- `p.type <: S` uses the checked term, including the body of a function literal. -/
  | singleton (checked : Trm.isTyped (.pure path) ctx typ) :
      Typ.isSubtype (.TSingleton path) ctx typ
  /-- `def transport(x: { type Type })(y: x.type)(a: x.Type): y.Type = a`.
  Swap the two aliases for the reverse direction. Both select the same checked member. -/
  | selectionAlias {first second : Pure _} (memberTyped : Trm.isTyped (.pure path) ctx (.TOnlyMember lower upper))
      (left : first.isTyped ctx (.TSingleton path)) (right : second.isTyped ctx (.TSingleton path)) :
      Typ.isSubtype (.TOnlySelection first) ctx (.TOnlySelection second)

/-- `path.isTyped ctx typ` reads a stable path's type for selection. It uses a function's declared signature.
`Trm.isTyped.pure` checks the body whenever the function is used as a term, including as a call argument.
`def keep(p: { type Type })(x: p.Type): p.Type = x`[^dot-iris]

[^dot-iris]: Corresponds to `path_typed` (`Γ t⊢ₚ p : T , i`) in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/typing/subtyping.v`). -/
inductive Pure.isTyped : {serial : Nat} → (path : Pure serial) → (ctx : CompilerCtx) → (typ : Typ serial) → Prop where
  | variable {path : Pure _} (hasVar : ctx.hasVariable path typ) : path.isTyped ctx typ
  | literal (repr : String) : Pure.isTyped (.val (.lit repr)) ctx .TLit

  | function : Pure.isTyped (.val (.fn input output body)) ctx (.TFn input output)
  | primitiveFunction {output : Binded _ .typ} {op} (sound : output.isSatisfiedByPrimitive ctx op) :
      Pure.isTyped (.val (.fnPrimitive output op)) ctx (.TFn .TLit output)

  | onlyTypeDefinition : Pure.isTyped (.val (.onlyTypeDef typ)) ctx (.TOnlyMember typ typ)

  /-- `def keep(x: Any): x.type = x`. Only a checked pure term can introduce its own singleton. -/
  | singleton {path : Pure _} (checked : Trm.isTyped (.pure path) ctx typ) :
      path.isTyped ctx (.TSingleton path)
  | subsumption {path : Pure _} {src} (base : path.isTyped ctx src) (sub : src.isSubtype ctx dst) : path.isTyped ctx dst

/-- Declarative call-site typing judgment: `callee.hasCallResult ctx arg result` assigns result type `result` to a call
on a callee of type `callee` with argument `arg`, supporting dependent instantiation, avoidance, and intersection/union
overloads without collapsing function intersections.
`def call[A, R](f: A => R, a: A): R = f(a)` -/
inductive Typ.hasCallResult :
    {serial : Nat} → (callee : Typ serial) → (ctx : CompilerCtx) → (arg : Trm serial) → (result : Typ serial) → Prop where
  | pure {output : Binded _ .typ} (typed : Trm.isTyped (.pure path) ctx input) (inst : output.instantiatesTo path typ) :
      Typ.hasCallResult (.TFn input output) ctx (.pure path) typ
  | avoid {arg : Trm _} {typ result : Typ _} {wide} (argTyped : arg.isTyped ctx typ) (domain : typ.isSubtype ctx input)
      (avoid : Typ.isSubtype (output.apply .only) (ctx.extend typ) wide) (fresh : result.weakensTo wide) :
      Typ.hasCallResult (.TFn input output) ctx arg result

  | subsumption {source target : Typ _} (sub : source.isSubtype ctx target)
      (call : target.hasCallResult ctx arg result) : source.hasCallResult ctx arg result

  | and {typ₁ typ₂ : Typ _} (left : typ₁.hasCallResult ctx arg result₁) (right : typ₂.hasCallResult ctx arg result₂) :
      Typ.hasCallResult (.TAnd typ₁ typ₂) ctx arg (.TAnd result₁ result₂)
  | or {typ₁ typ₂ : Typ _} (left : typ₁.hasCallResult ctx arg result₁) (right : typ₂.hasCallResult ctx arg result₂) :
      Typ.hasCallResult (.TOr typ₁ typ₂) ctx arg (.TOr result₁ result₂)

/-- Declarative term-typing judgment: `term.isTyped ctx typ` derives type `typ` for term `term` in context `ctx`.
`val result: Int = ((x: Int) => x)(42)`[^dot-iris]

[^dot-iris]: Corresponds to `typed` (`Γ t⊢ₜ e : T`) in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/typing/typing.v`). -/
inductive Trm.isTyped : {serial : Nat} → (term : Trm serial) → (ctx : CompilerCtx) → (typ : Typ serial) → Prop where
  | pure {path : Pure _} (pathTyped : path.isTyped ctx typ)
      (check : ∀ {input output body} (_isFn : path = .val (.fn input output body)),
        Trm.isTyped (body.apply .only) (ctx.extend input) (output.apply .only)) :
      Trm.isTyped (.pure path) ctx typ
  | apply {fn : Trm _} {callee} (fnTyped : fn.isTyped ctx callee)
      (call : callee.hasCallResult ctx arg result) : Trm.isTyped (.apply fn arg) ctx result

  | skip {term : Trm _} (termTyped : term.isTyped ctx (.TLater typ)) : Trm.isTyped (.skip term) ctx typ
  | subsumption {term : Trm _} {src} (base : term.isTyped ctx src) (sub : src.isSubtype ctx dst) : term.isTyped ctx dst

end

/-- Fundamental subtyping conjecture: every declarative subtyping derivation implies semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `fundamental_subtype` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/fundamental.v`). -/
def Typ.fundamentalSubtyping : Prop :=
  ∀ {serial} {ctx} {source : Typ serial} {target},
    source.isSubtype ctx target → source.isSemanticSubtype ctx target

namespace Trm

/-- Fundamental typing conjecture: every declaratively well-typed term is semantically well-typed[^dot-iris].

[^dot-iris]: Corresponds to `fundamental_typed` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/fundamental.v`). -/
def fundamentalSoundness : Prop :=
  ∀ {serial} {ctx} {term : Trm serial} {typ},
    term.isTyped ctx typ → term.isSemanticallyTyped ctx typ

/-- End-to-end type soundness conjecture: no closed well-typed term ever evaluates to stuck (`.yield none`) for any
fuel bound[^dot-iris].

[^dot-iris]: Corresponds to `type_soundness` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/fundamental.v`). -/
def typeSoundness : Prop :=
  ∀ {term : Trm} {typ : Typ},
    term.isTyped .empty typ →
      ∀ fuel : Nat,
        term.evaluate .empty fuel ≠ .yield none

open Iris.BI in
/-- Strengthened value-soundness conjecture: whenever a closed well-typed term evaluates to a runtime value `val`,
`val` semantically satisfies `typ` in the empty environment[^dot-iris].

[^dot-iris]: Value-level strengthening of `type_soundness` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/fundamental.v`). -/
def valueSoundness : Prop :=
  ∀ {term : Trm} {typ : Typ} {val},
    term.isTyped .empty typ →
      ∀ {fuel},
        term.evaluate .empty fuel = .yield (some val) → ⊢ (ExeTyp.mk typ .empty).isSemanticallySatisfiedBy val

end Trm

end Lp2lc.Active.SysDDiamond
