import «Lp2lc».Active.SysDDiamond.Soundness.SemTyping

/-!
Closed judgments use serial zero and empty bindings. A closure retains its definition
environment, including the free references of a stored type. The declarative rules take
weakening and stable substitution as semantic side conditions.

The examples in `Tests/Example/Conjecture.scala` illustrate the rules in Scala. Scala checks a
function literal's body at introduction (`PureTyping.function`) and compares dependent function
outputs at the wider source parameter (`Subtyping.function`); here `Pure.isTyped.function` reads
only the declared signature while `Trm.isTyped.pure` checks the body, and
`CompilerTyp.isSubtype.function` compares outputs under the narrowed target input `input₂`.
Scala checks a primitive's function type; here `Binded.isSatisfiedByPrimitive` also requires the
primitive to satisfy its declared result type for every literal argument. Scala uses a selected
type's upper bound `upper` directly; here `CompilerTyp.isSubtype.selectionUpper` yields
`TLater upper`, and `Trm.isTyped.skip` spends one evaluation step to remove that guard.
-/

namespace Lp2lc.Active.SysDDiamond

mutual

/-- Declarative subtyping judgment: `source.isSubtype target` (`source ≤ target`) means that `source` and `target` share
a lexical context and a value of type `source` can be used at type `target`[^dot-iris].

[^dot-iris]: Corresponds to `subtype` (`Γ t⊢ₜ T1 <:[ i ] T2`) in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/typing/subtyping.v`). -/
inductive CompilerTyp.isSubtype : (source target : CompilerTyp) → Prop where
  | reflexive {typ : CompilerTyp} : typ.isSubtype typ
  | transitive {source middle : CompilerTyp} (left : source.isSubtype middle) (right : middle.isSubtype target) :
      source.isSubtype target

  | top {typ : CompilerTyp} : typ.isSubtype { typ with value := .TTop }
  | bottom : CompilerTyp.isSubtype { typ with value := .TBot } typ

  | andLeft : CompilerTyp.isSubtype ⟨serial, .TAnd typ₁ typ₂, ctx⟩ ⟨serial, typ₁, ctx⟩
  | andRight : CompilerTyp.isSubtype ⟨serial, .TAnd typ₁ typ₂, ctx⟩ ⟨serial, typ₂, ctx⟩
  | andIntroduction {source : CompilerTyp} {typ₁ typ₂} (left : source.isSubtype { source with value := typ₁ })
      (right : source.isSubtype { source with value := typ₂ }) :
      source.isSubtype { source with value := .TAnd typ₁ typ₂ }

  | orLeft : CompilerTyp.isSubtype ⟨serial, typ₁, ctx⟩ ⟨serial, .TOr typ₁ typ₂, ctx⟩
  | orRight : CompilerTyp.isSubtype ⟨serial, typ₂, ctx⟩ ⟨serial, .TOr typ₁ typ₂, ctx⟩
  | orElimination {target typ₁ typ₂}
      (left : CompilerTyp.isSubtype { target with value := typ₁ } target)
      (right : CompilerTyp.isSubtype { target with value := typ₂ } target) :
      CompilerTyp.isSubtype { target with value := .TOr typ₁ typ₂ } target

  | member (lower : CompilerTyp.isSubtype ⟨serial, lower₂, ctx⟩ ⟨serial, lower₁, ctx⟩)
      (upper : CompilerTyp.isSubtype ⟨serial, upper₁, ctx⟩ ⟨serial, upper₂, ctx⟩) :
      CompilerTyp.isSubtype ⟨serial, .TOnlyMember lower₁ upper₁, ctx⟩ ⟨serial, .TOnlyMember lower₂ upper₂, ctx⟩
  | tighten : CompilerTyp.isSubtype ⟨serial, .TAnd (.TOnlyMember lower₁ upper₁) (.TOnlyMember lower₂ upper₂), ctx⟩
      ⟨serial, .TOnlyMember (.TOr lower₁ lower₂) (.TAnd upper₁ upper₂), ctx⟩

  | function (domain : CompilerTyp.isSubtype ⟨serial, input₂, ctx⟩ ⟨serial, input₁, ctx⟩)
      (codomain : CompilerTyp.isSubtype ⟨serial + 1, output₁.apply .only, ctx.extend input₂⟩
        ⟨serial + 1, output₂.apply .only, ctx.extend input₂⟩) :
      CompilerTyp.isSubtype ⟨serial, .TFn input₁ output₁, ctx⟩ ⟨serial, .TFn input₂ output₂, ctx⟩

  | selectionLower {path : Pure serial} (pathTyped : path.isTyped ⟨serial, .TOnlyMember lower upper, ctx⟩) :
      CompilerTyp.isSubtype ⟨serial, lower, ctx⟩ ⟨serial, .TOnlySelection path, ctx⟩
  | selectionUpper {path : Pure serial} (pathTyped : path.isTyped ⟨serial, .TOnlyMember lower upper, ctx⟩) :
      CompilerTyp.isSubtype ⟨serial, .TOnlySelection path, ctx⟩ ⟨serial, .TLater upper, ctx⟩
  /-- `p.type <: S` uses the checked term, including the body of a function literal. -/
  | singleton {path : Pure serial} (checked : Trm.isTyped (.pure path) typ) :
      CompilerTyp.isSubtype ⟨serial, .TSingleton path, typ.captured⟩ typ
  /-- `def transport(x: { type Type })(y: x.type)(a: x.Type): y.Type = a`.
  Swap the two aliases for the reverse direction. Both select the same checked member. -/
  | selectionAlias {first second path : Pure serial}
      (memberTyped : Trm.isTyped (.pure path) ⟨serial, .TOnlyMember lower upper, ctx⟩)
      (left : first.isTyped ⟨serial, .TSingleton path, ctx⟩) (right : second.isTyped ⟨serial, .TSingleton path, ctx⟩) :
      CompilerTyp.isSubtype ⟨serial, .TOnlySelection first, ctx⟩ ⟨serial, .TOnlySelection second, ctx⟩
      -- TODO: unlike value, type & propositions can't benefit from dot-notations, def like this should not be in the namespace of the caller

/-- `path.isTyped typ` reads a stable path's type for selection. It uses a function's declared signature.
`Trm.isTyped.pure` checks the body whenever the function is used as a term, including as a call argument.
`def keep(p: { type Type })(x: p.Type): p.Type = x`[^dot-iris]

[^dot-iris]: Corresponds to `path_typed` (`Γ t⊢ₚ p : T , i`) in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/typing/subtyping.v`). -/
inductive Pure.isTyped : {serial : Nat} → (path : Pure serial) → (typ : CompilerTyp) → Prop where
  | variable {path : Pure serial} {typ : CompilerTyp} (hasVariable : typ.hasVariable path) : path.isTyped typ
  | literal (repr : String) : Pure.isTyped (serial := serial) (.val (.lit repr)) ⟨serial, .TLit, ctx⟩

  | function : Pure.isTyped (.val (.fn input output body)) ⟨_, .TFn input output, ctx⟩
  | primitiveFunction {output : Binded serial .typ} {op} (sound : output.isSatisfiedByPrimitive ctx op) :
      Pure.isTyped (.val (.fnPrimitive output op)) ⟨serial, .TFn .TLit output, ctx⟩

  | onlyTypeDefinition : Pure.isTyped (.val (.onlyTypeDef typ)) ⟨_, .TOnlyMember typ typ, ctx⟩

  /-- `def keep(x: Any): x.type = x`. Only a checked pure term can introduce its own singleton. -/
  | singleton {path : Pure serial} (checked : Trm.isTyped (.pure path) typ) :
      path.isTyped ⟨serial, .TSingleton path, typ.captured⟩
  | subsumption {path : Pure serial} {source} (base : path.isTyped source)
      (subtype : source.isSubtype target) : path.isTyped target

/-- Declarative call-site typing judgment: `callee.hasCallResult arg result` assigns result type `result` to a call
on a callee of type `callee` with argument `arg`, supporting dependent instantiation, avoidance, and intersection/union
overloads without collapsing function intersections.
`def call[A, R](f: A => R, a: A): R = f(a)` -/
inductive CompilerTyp.hasCallResult :
    {serial : Nat} → (callee : CompilerTyp) → (arg : Trm serial) → (result : CompilerTyp) → Prop where
  | pure {output : Binded serial .typ} (typed : Trm.isTyped (.pure path) ⟨serial, input, ctx⟩)
      (instantiates : output.instantiatesTo path typ) :
      CompilerTyp.hasCallResult ⟨serial, .TFn input output, ctx⟩ (.pure path) ⟨serial, typ, ctx⟩
  | avoid {arg : Trm serial} (argTyped : arg.isTyped ⟨serial, typ, ctx⟩)
      (domain : CompilerTyp.isSubtype ⟨serial, typ, ctx⟩ ⟨serial, input, ctx⟩)
      (widened : CompilerTyp.isSubtype ⟨serial + 1, output.apply .only, ctx.extend typ⟩
        ⟨serial + 1, wide, ctx.extend typ⟩)
      (fresh : result.weakensTo wide) :
      CompilerTyp.hasCallResult ⟨serial, .TFn input output, ctx⟩ arg ⟨serial, result, ctx⟩

  | subsumption {source : CompilerTyp} {target} (subtype : source.isSubtype target)
      (call : target.hasCallResult arg result) : source.hasCallResult arg result

  | and {arg : Trm serial} (left : CompilerTyp.hasCallResult ⟨serial, typ₁, ctx⟩ arg ⟨serial, result₁, ctx⟩)
      (right : CompilerTyp.hasCallResult ⟨serial, typ₂, ctx⟩ arg ⟨serial, result₂, ctx⟩) :
      CompilerTyp.hasCallResult ⟨serial, .TAnd typ₁ typ₂, ctx⟩ arg ⟨serial, .TAnd result₁ result₂, ctx⟩
  | or {arg : Trm serial} (left : CompilerTyp.hasCallResult ⟨serial, typ₁, ctx⟩ arg ⟨serial, result₁, ctx⟩)
      (right : CompilerTyp.hasCallResult ⟨serial, typ₂, ctx⟩ arg ⟨serial, result₂, ctx⟩) :
      CompilerTyp.hasCallResult ⟨serial, .TOr typ₁ typ₂, ctx⟩ arg ⟨serial, .TOr result₁ result₂, ctx⟩

/-- Declarative term-typing judgment: `term.isTyped typ` derives type `typ` for term `term`.
`val result: Int = ((x: Int) => x)(42)`[^dot-iris]

[^dot-iris]: Corresponds to `typed` (`Γ t⊢ₜ e : T`) in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/typing/typing.v`). -/
inductive Trm.isTyped : {serial : Nat} → (term : Trm serial) → (typ : CompilerTyp) → Prop where
  | pure {path : Pure serial} (pathTyped : path.isTyped typ)
      (check : ∀ {input output body} (_isFunction : path = .val (.fn input output body)),
        Trm.isTyped (body.apply .only) ⟨serial + 1, output.apply .only, typ.captured.extend input⟩) :
      Trm.isTyped (.pure path) typ
  | apply {fn : Trm serial} {callee : CompilerTyp} (fnTyped : fn.isTyped callee)
      (call : callee.hasCallResult arg result) : Trm.isTyped (.apply fn arg) result

  | skip {term : Trm serial} (termTyped : term.isTyped ⟨serial, .TLater typ, ctx⟩) :
      Trm.isTyped (.skip term) ⟨serial, typ, ctx⟩
  | subsumption {term : Trm serial} {source} (base : term.isTyped source)
      (subtype : source.isSubtype target) : term.isTyped target

end

/-- Exposes declarative subtyping `CompilerTyp.isSubtype` through `≤`. -/
instance : LE CompilerTyp := ⟨CompilerTyp.isSubtype⟩

/-- Fundamental subtyping conjecture: every declarative subtyping derivation implies semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `fundamental_subtype` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/fundamental.v`). -/
def CompilerTyp.fundamentalSubtyping : Prop :=
  ∀ {source : CompilerTyp} {target},
    source ≤ target → source.isSemanticSubtype target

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
  ∀ {term : Trm} {typ : Typ},
    term.isTyped ⟨0, typ, .empty⟩ →
      ∀ fuel : Nat,
        term.evaluate .empty fuel ≠ .yield none

/-- Strengthened value-soundness conjecture: whenever a closed well-typed term evaluates to a runtime value `val`,
`val` semantically satisfies `typ` in the empty environment at every step index[^dot-iris].

[^dot-iris]: Value-level strengthening of `type_soundness` in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/fundamental.v`). -/
def valueSoundness : Prop :=
  ∀ {term : Trm} {typ : Typ} {val},
    term.isTyped ⟨0, typ, .empty⟩ →
      ∀ {fuel},
        term.evaluate .empty fuel = .yield (some val) →
          ∀ step,
            val.canInhabit ⟨_, typ, .empty⟩ step

end Trm

end Lp2lc.Active.SysDDiamond
