import «Lp2lc».Active.SysDDiamond.Soundness.SemTyping

/-!
Closed judgments use serial zero and empty bindings. A closure retains its definition
environment, including the free references of a stored type. The declarative rules take
weakening and stable substitution as semantic side conditions.

The examples in `Tests/Example/Conjecture.scala` illustrate the rules in Scala. Scala checks a
function literal's body at introduction (`PureTyping.function`) and compares dependent function
outputs at the wider source parameter (`Subtyping.function`); here `Pure.isTyped.function` reads
only the declared signature while `Trm.isTyped.pure` checks the body, and
`Typ.isSubtype.function` compares outputs under the narrowed target input `input₂`.
Scala checks a primitive's function type; here `Binded.isSatisfiedByPrimitive` also requires the
primitive to satisfy its declared result type for every literal argument. Scala uses a selected
type's upper bound `upper` directly; here `Typ.isSubtype.selectionUpper` yields
`TLater upper`, and `Trm.isTyped.skip` spends one evaluation step to remove that guard.
-/

namespace Lp2lc.Active.SysDDiamond

mutual

-- LATER: to avoid boilerplate, it's easier to use explicit namespace block to contain inductive type and constructors

/-- Declarative subtyping judgment: `source.isSubtype ctx target` means that in `ctx`, a value of type `source`
can be used at type `target`[^dot-iris].

[^dot-iris]: Corresponds to `subtype` (`Γ t⊢ₜ T1 <:[ i ] T2`) in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/typing/subtyping.v`). -/
inductive Typ.isSubtype : {serial : Nat} → (ctx : CompilerCtx) → (source target : Typ serial) → Prop where
  | reflexive {typ : Typ serial} : typ.isSubtype ctx typ
  | transitive {source middle : Typ serial} (left : source.isSubtype ctx middle) (right : middle.isSubtype ctx target) :
      source.isSubtype ctx target

  | top {typ : Typ serial} : typ.isSubtype ctx .TTop
  | bottom {typ} : Typ.isSubtype ctx .TBot typ

  | andLeft {typ₁ : Typ serial} : Typ.isSubtype ctx (.TAnd typ₁ typ₂) typ₁
  | andRight {typ₂ : Typ serial} : Typ.isSubtype ctx (.TAnd typ₁ typ₂) typ₂
  | andIntroduction {source : Typ serial} (left : source.isSubtype ctx typ₁) (right : source.isSubtype ctx typ₂) :
      source.isSubtype ctx (.TAnd typ₁ typ₂)

  | orLeft {typ₁ : Typ serial} : typ₁.isSubtype ctx (.TOr typ₁ typ₂)
  | orRight {typ₂ : Typ serial} : typ₂.isSubtype ctx (.TOr typ₁ typ₂)
  | orElimination {typ₁ typ₂ : Typ serial} (left : typ₁.isSubtype ctx target) (right : typ₂.isSubtype ctx target) :
      Typ.isSubtype ctx (.TOr typ₁ typ₂) target

  | member {lower₂ upper₁ : Typ serial} (lower : lower₂.isSubtype ctx lower₁) (upper : upper₁.isSubtype ctx upper₂) :
      Typ.isSubtype ctx (.TOnlyMember lower₁ upper₁) (.TOnlyMember lower₂ upper₂)
  | tighten {lower₁ : Typ serial} :
      Typ.isSubtype ctx (.TAnd (.TOnlyMember lower₁ upper₁) (.TOnlyMember lower₂ upper₂))
        (.TOnlyMember (.TOr lower₁ lower₂) (.TAnd upper₁ upper₂))

  | function {input₂ : Typ serial} (domain : input₂.isSubtype ctx input₁)
      (codomain : Typ.isSubtype (ctx.extend input₂) (output₁.apply .only) (output₂.apply .only)) :
      Typ.isSubtype ctx (.TFn input₁ output₁) (.TFn input₂ output₂)

  | selectionLower {path : Pure serial} {lower : Typ serial}
      (pathTyped : path.isTyped ⟨serial, .TOnlyMember lower upper, ctx⟩) :
      lower.isSubtype ctx (.TOnlySelection path)
  | selectionUpper {path : Pure serial} (pathTyped : path.isTyped ⟨serial, .TOnlyMember lower upper, ctx⟩) :
      Typ.isSubtype ctx (.TOnlySelection path) (.TLater upper)
      -- TODO: there are 2 references of Trm.isTyped and they are all about pure expressions, should use Pure.isTyped instead.
  /-- `p.type <: S` uses the checked term, including the body of a function literal. -/
  | singleton {path : Pure serial} (checked : Trm.isTyped (.pure path) ⟨serial, typ, ctx⟩) :
      Typ.isSubtype ctx (.TSingleton path) typ
  /-- `def transport(x: { type Type })(y: x.type)(a: x.Type): y.Type = a`.
  Swap the two aliases for the reverse direction. Both select the same checked member. -/
  | selectionAlias {first second path : Pure serial}
      (memberTyped : Trm.isTyped (.pure path) ⟨serial, .TOnlyMember lower upper, ctx⟩)
      (left : first.isTyped ⟨serial, .TSingleton path, ctx⟩) (right : second.isTyped ⟨serial, .TSingleton path, ctx⟩) :
      Typ.isSubtype ctx (.TOnlySelection first) (.TOnlySelection second)

/-- `path.isTyped typ` reads a stable path's type for selection. It uses a function's declared signature.
`Trm.isTyped.pure` checks the body whenever the function is used as a term, including as a call argument.
`def keep(p: { type Type })(x: p.Type): p.Type = x`[^dot-iris]

[^dot-iris]: Corresponds to `path_typed` (`Γ t⊢ₚ p : T , i`) in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/typing/subtyping.v`). -/
inductive Pure.isTyped : {serial : Nat} → (path : Pure serial) → (typ : CompilerTyp) → Prop where
  | variable {path : Pure serial} {typ} (hasVariable : typ.hasVariable path) : path.isTyped typ
  | literal (repr : String) : Pure.isTyped (serial := serial) (.val (.lit repr)) ⟨serial, .TLit, ctx⟩

  | function : Pure.isTyped (.val (.fn input output body)) ⟨_, .TFn input output, ctx⟩
  | primitiveFunction {output : Binded serial .typ} {op} (sound : output.isSatisfiedByPrimitive ctx op) :
      Pure.isTyped (.val (.fnPrimitive output op)) ⟨serial, .TFn .TLit output, ctx⟩

  | onlyTypeDefinition : Pure.isTyped (.val (.onlyTypeDef typ)) ⟨_, .TOnlyMember typ typ, ctx⟩

  /-- `def keep(x: Any): x.type = x`. Only a checked pure term can introduce its own singleton. -/
  | singleton {path : Pure serial} (checked : Trm.isTyped (.pure path) typ) :
      path.isTyped ⟨serial, .TSingleton path, typ.captured⟩
  | subsumption {path : Pure serial} (base : path.isTyped ⟨serial, source, ctx⟩)
      (subtype : source.isSubtype ctx target) : path.isTyped ⟨serial, target, ctx⟩

/-- Declarative call-site typing judgment: `callee.hasCallResult arg result` assigns result type `result` to a call
on a callee of type `callee` with argument `arg`, supporting dependent instantiation, avoidance, and intersection/union
overloads without collapsing function intersections.
`def call[A, R](f: A => R, a: A): R = f(a)` -/
inductive CompilerTyp.hasCallResult :
    {serial : Nat} → (callee : CompilerTyp) → (arg : Trm serial) → (result : CompilerTyp) → Prop where
  | pure {output : Binded serial .typ} (typed : Trm.isTyped (.pure path) ⟨serial, input, ctx⟩)
      (instantiates : output.instantiatesTo path typ) :
      (⟨serial, .TFn input output, ctx⟩ : CompilerTyp).hasCallResult (.pure path) ⟨serial, typ, ctx⟩
  | avoid {arg : Trm serial} (argTyped : arg.isTyped ⟨serial, typ, ctx⟩)
      (domain : typ.isSubtype ctx input)
      (widened : Typ.isSubtype (ctx.extend typ) (output.apply .only) wide)
      (fresh : result.weakensTo wide) :
      (⟨serial, .TFn input output, ctx⟩ : CompilerTyp).hasCallResult arg ⟨serial, result, ctx⟩

  | subsumption {arg : Trm serial} {source : Typ serial} (subtype : source.isSubtype ctx target)
      (call : (⟨serial, target, ctx⟩ : CompilerTyp).hasCallResult arg result) :
      (⟨serial, source, ctx⟩ : CompilerTyp).hasCallResult arg result

  | and {arg : Trm serial} (left : (⟨serial, typ₁, ctx⟩ : CompilerTyp).hasCallResult arg ⟨serial, result₁, ctx⟩)
      (right : (⟨serial, typ₂, ctx⟩ : CompilerTyp).hasCallResult arg ⟨serial, result₂, ctx⟩) :
      (⟨serial, .TAnd typ₁ typ₂, ctx⟩ : CompilerTyp).hasCallResult arg ⟨serial, .TAnd result₁ result₂, ctx⟩
  | or {arg : Trm serial} (left : (⟨serial, typ₁, ctx⟩ : CompilerTyp).hasCallResult arg ⟨serial, result₁, ctx⟩)
      (right : (⟨serial, typ₂, ctx⟩ : CompilerTyp).hasCallResult arg ⟨serial, result₂, ctx⟩) :
      (⟨serial, .TOr typ₁ typ₂, ctx⟩ : CompilerTyp).hasCallResult arg ⟨serial, .TOr result₁ result₂, ctx⟩

/-- Declarative term-typing judgment: `term.isTyped typ` derives type `typ` for term `term`.
`val result: Int = ((x: Int) => x)(42)`[^dot-iris]

[^dot-iris]: Corresponds to `typed` (`Γ t⊢ₜ e : T`) in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/typing/typing.v`). -/
inductive Trm.isTyped : {serial : Nat} → (term : Trm serial) → (typ : CompilerTyp) → Prop where
  | pure {path : Pure serial} (pathTyped : path.isTyped typ)
      (check : ∀ {input output body} (_isFunction : path = .val (.fn input output body)),
        Trm.isTyped (body.apply .only) ⟨serial + 1, output.apply .only, typ.captured.extend input⟩) :
      Trm.isTyped (.pure path) typ
  | apply {fn : Trm serial} {callee} (fnTyped : fn.isTyped callee)
      (call : callee.hasCallResult arg result) : Trm.isTyped (.apply fn arg) result

  | skip {term : Trm serial} (termTyped : term.isTyped ⟨serial, .TLater typ, ctx⟩) :
      Trm.isTyped (.skip term) ⟨serial, typ, ctx⟩
  | subsumption {term : Trm serial} (base : term.isTyped ⟨serial, source, ctx⟩)
      (subtype : source.isSubtype ctx target) : term.isTyped ⟨serial, target, ctx⟩

end

/-- Compare closures by declarative subtyping when they have the same depth and captured bindings. -/
instance : LE CompilerTyp where
  le source target :=
    ∃ typ,
      target = { source with value := typ } ∧ source.value.isSubtype source.captured typ

/-- Fundamental subtyping conjecture: every declarative subtyping derivation implies semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `fundamental_subtype` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/fundamental.v`). -/
def Typ.fundamentalSubtyping : Prop :=
  ∀ {serial ctx} {source target : Typ serial},
    source.isSubtype ctx target → source.isSemanticSubtype ctx target

namespace Trm

/-- Fundamental typing conjecture: every declaratively well-typed term is semantically well-typed[^dot-iris].

[^dot-iris]: Corresponds to `fundamental_typed` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/fundamental.v`). -/
def fundamentalSoundness : Prop :=
  ∀ {serial} {term : Trm serial} {typ},
    term.isTyped typ → term.isSemanticallyTyped typ

/-- End-to-end type soundness conjecture: no closed well-typed term ever evaluates to stuck (`.yield none`) for any
fuel bound[^dot-iris].

[^dot-iris]: Corresponds to `type_soundness` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/fundamental.v`). -/
def typeSoundness : Prop :=
  ∀ {term : Trm} {typ},
    term.isTyped ⟨0, typ, .empty⟩ →
      ∀ fuel : Nat,
        term.evaluate .empty fuel ≠ .yield none

/-- Strengthened value-soundness conjecture: whenever a closed well-typed term evaluates to a runtime value `val`,
`val` semantically satisfies `typ` in the empty environment at every step index[^dot-iris].

[^dot-iris]: Value-level strengthening of `type_soundness` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/fundamental.v`). -/
def valueSoundness : Prop :=
  ∀ {term : Trm} {typ val},
    term.isTyped ⟨0, typ, .empty⟩ →
      ∀ {fuel},
        term.evaluate .empty fuel = .yield (some val) →
          ∀ step,
            val.canInhabit ⟨_, typ, .empty⟩ step

end Trm

end Lp2lc.Active.SysDDiamond
