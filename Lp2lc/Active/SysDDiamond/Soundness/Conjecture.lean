import «Lp2lc».Active.SysDDiamond.Soundness.SemTyping

/-!
Closed judgments use serial zero and empty bindings. A closure retains its definition
environment, including the free references of a stored type. The declarative rules take
weakening and stable substitution as semantic side conditions.

Scala checks a function body when the literal is declared (`PureTyping.function` in
`Tests/Example/Conjecture.scala`). Here the declaration supplies its signature immediately.
The last index of subtyping and pure typing reports the literals used, without inspecting
their bodies. Compilation validates their annotations and bodies before accepting a term.

Scala compares dependent function outputs at the wider source parameter (`Subtyping.function`), whereas
`Typ.isSubtype.function` compares outputs under the narrowed target input `input₂`. Scala checks
a primitive's function type. During annotation formation, `Binded.isSatisfiedByPrimitive`
also checks the callback against its declared output for every literal argument.
Scala uses a selected type's upper bound `upper` directly. Here `Typ.isSubtype.selectionUpper`
yields `TLater upper`, and `Trm.isTyped.skip` spends one evaluation step to remove that guard.
-/

namespace Lp2lc.Active.SysDDiamond

mutual

-- LATER: to avoid boilerplate, it's easier to use explicit namespace block to contain inductive type and constructors

/-- Declarative subtyping judgment: `source.isSubtype ctx target declarations` compares the types
in `ctx` and reports the declarations relied on for the comparison[^dot-iris].

[^dot-iris]: Corresponds to `subtype` (`Γ t⊢ₜ T1 <:[ i ] T2`) in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/typing/subtyping.v`). -/
inductive Typ.isSubtype : {serial : Nat} → (ctx : CompilerCtx) → (source target : Typ serial) →
    (declarations : List (Scoped (Val ·) CompilerCtx)) → Prop where
  | reflexive {typ : Typ serial} : typ.isSubtype ctx typ []
  | transitive {source middle : Typ serial}
      (left : source.isSubtype ctx middle uses₁) (right : middle.isSubtype ctx target uses₂) :
      source.isSubtype ctx target (uses₁ ++ uses₂)

  | top {typ : Typ serial} : typ.isSubtype ctx .TTop []
  | bottom {typ} : Typ.isSubtype ctx .TBot typ []

  | andLeft {typ₁ : Typ serial} : Typ.isSubtype ctx (.TAnd typ₁ typ₂) typ₁ []
  | andRight {typ₂ : Typ serial} : Typ.isSubtype ctx (.TAnd typ₁ typ₂) typ₂ []
  | andIntroduction {source : Typ serial}
      (left : source.isSubtype ctx typ₁ uses₁) (right : source.isSubtype ctx typ₂ uses₂) :
      source.isSubtype ctx (.TAnd typ₁ typ₂) (uses₁ ++ uses₂)

  | orLeft {typ₁ : Typ serial} : typ₁.isSubtype ctx (.TOr typ₁ typ₂) []
  | orRight {typ₂ : Typ serial} : typ₂.isSubtype ctx (.TOr typ₁ typ₂) []
  | orElimination {typ₁ typ₂ : Typ serial}
      (left : typ₁.isSubtype ctx target uses₁) (right : typ₂.isSubtype ctx target uses₂) :
      Typ.isSubtype ctx (.TOr typ₁ typ₂) target (uses₁ ++ uses₂)

  | member {lower₂ upper₁ : Typ serial}
      (lower : lower₂.isSubtype ctx lower₁ uses₁) (upper : upper₁.isSubtype ctx upper₂ uses₂) :
      Typ.isSubtype ctx (.TOnlyMember lower₁ upper₁) (.TOnlyMember lower₂ upper₂) (uses₁ ++ uses₂)
  | tighten {lower₁ : Typ serial} :
      Typ.isSubtype ctx (.TAnd (.TOnlyMember lower₁ upper₁) (.TOnlyMember lower₂ upper₂))
        (.TOnlyMember (.TOr lower₁ lower₂) (.TAnd upper₁ upper₂)) []

  | function {input₂ : Typ serial} (domain : input₂.isSubtype ctx input₁ uses₁)
      (codomain : Typ.isSubtype (ctx.extend input₂) (output₁.apply .only) (output₂.apply .only) uses₂) :
      Typ.isSubtype ctx (.TFn input₁ output₁) (.TFn input₂ output₂) (uses₁ ++ uses₂)

  | selectionLower {path : Pure serial} {lower : Typ serial}
      (pathTyped : path.isTyped ⟨serial, .TOnlyMember lower upper, ctx⟩ uses) :
      lower.isSubtype ctx (.TOnlySelection path) uses
  | selectionUpper {path : Pure serial} (pathTyped : path.isTyped ⟨serial, .TOnlyMember lower upper, ctx⟩ uses) :
      Typ.isSubtype ctx (.TOnlySelection path) (.TLater upper) uses
  /-- `p.type <: S` widens a singleton to any type of its pure expression. -/
  | singleton {path : Pure serial} (pathTyped : path.isTyped ⟨serial, typ, ctx⟩ uses) :
      Typ.isSubtype ctx (.TSingleton path) typ uses
  /-- `def transport(x: { type Type })(y: x.type)(a: x.Type): y.Type = a`.
  Swap the two aliases for the reverse direction. Both select the same typed member. -/
  | selectionAlias {first second path : Pure serial}
      (memberTyped : path.isTyped ⟨serial, .TOnlyMember lower upper, ctx⟩ uses₁)
      (left : first.isTyped ⟨serial, .TSingleton path, ctx⟩ uses₂)
      (right : second.isTyped ⟨serial, .TSingleton path, ctx⟩ uses₃) :
      Typ.isSubtype ctx (.TOnlySelection first) (.TOnlySelection second) (uses₁ ++ uses₂ ++ uses₃)

/-- Declarative pure-expression typing judgment: `path.isTyped typ declarations` reads a stable expression’s
type directly from its declaration and reports the annotations to compile.
`def keep(p: { type Type })(x: p.Type): p.Type = x`[^dot-iris]

[^dot-iris]: Corresponds to `path_typed` (`Γ t⊢ₚ p : T , i`) in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/typing/subtyping.v`). -/
inductive Pure.isTyped : {serial : Nat} → (path : Pure serial) → (typ : CompilerTyp) →
    (declarations : List (Scoped (Val ·) CompilerCtx)) → Prop where
  | variable {path : Pure serial} {typ} (hasVariable : typ.hasVariable path) : path.isTyped typ []
  | literal (repr : String) : Pure.isTyped (serial := serial) (.val (.lit repr)) ⟨serial, .TLit, ctx⟩ []

  | function {input : Typ serial} : Pure.isTyped (.val (.fn input output body)) ⟨serial, .TFn input output, ctx⟩
      [⟨serial, .fn input output body, ctx⟩]
  | primitiveFunction {output : Binded serial .typ} :
      Pure.isTyped (.val (.fnPrimitive output op)) ⟨serial, .TFn .TLit output, ctx⟩
      [⟨serial, .fnPrimitive output op, ctx⟩]

  | onlyTypeDefinition : Pure.isTyped (.val (.onlyTypeDef typ)) ⟨_, .TOnlyMember typ typ, ctx⟩
      [⟨_, .onlyTypeDef typ, ctx⟩]

  /-- `def keep(x: Any): x.type = x`. Only a typed pure expression can introduce its own singleton. -/
  | singleton {path : Pure serial} (pathTyped : path.isTyped typ uses) :
      path.isTyped ⟨serial, .TSingleton path, typ.captured⟩ uses
  | subsumption {path : Pure serial} (base : path.isTyped ⟨serial, source, ctx⟩ uses₁)
      (subtype : source.isSubtype ctx target uses₂) : path.isTyped ⟨serial, target, ctx⟩ (uses₁ ++ uses₂)

end

mutual

/-- A path exposes a member after `depth` selections. Resolve references in their declaration scope. -/
inductive Pure.exposesMember : {serial : Nat} → (ctx : CompilerCtx) → (path : Pure serial) → (depth : Nat) → Prop where
  | variable {path : Pure serial} {entry : CompilerTyp} (found : path.lookup ctx = some entry)
      (member : entry.value.exposesMember entry.captured depth) : path.exposesMember ctx depth
  | definition : Pure.exposesMember ctx (.val (.onlyTypeDef typ)) 0
  | selected {typ : Typ serial} (member : typ.exposesMember ctx depth) :
      Pure.exposesMember ctx (.val (.onlyTypeDef typ)) (depth + 1)

/-- Follow member declarations and singleton aliases for formation only. A union must expose
the member in both alternatives. No bound ordering or subtyping derivation is required. -/
inductive Typ.exposesMember : {serial : Nat} → (ctx : CompilerCtx) → (typ : Typ serial) → (depth : Nat) → Prop where
  | bottom : Typ.exposesMember ctx .TBot depth
  | member : Typ.exposesMember ctx (.TOnlyMember lower upper) 0
  | upper {upper : Typ serial} (member : upper.exposesMember ctx depth) :
      Typ.exposesMember ctx (.TOnlyMember lower upper) (depth + 1)
  | singleton {path : Pure serial} (member : path.exposesMember ctx depth) :
      Typ.exposesMember ctx (.TSingleton path) depth
  | selection {path : Pure serial} (member : path.exposesMember ctx (depth + 1)) :
      Typ.exposesMember ctx (.TOnlySelection path) depth
  | andLeft {left : Typ serial} (member : left.exposesMember ctx depth) :
      Typ.exposesMember ctx (.TAnd left right) depth
  | andRight {right : Typ serial} (member : right.exposesMember ctx depth) :
      Typ.exposesMember ctx (.TAnd left right) depth
  | or {left right : Typ serial} (first : left.exposesMember ctx depth) (second : right.exposesMember ctx depth) :
      Typ.exposesMember ctx (.TOr left right) depth

end

mutual

/-- Standalone annotation formation. Open each output under its declared input. The last index
reports bodies nested in paths, paired with their expected types for later compilation. -/
inductive Typ.isWellFormed :
    {serial : Nat} → (ctx : CompilerCtx) → (typ : Typ serial) →
    (bodies : List (Σ expected : CompilerTyp, Trm expected.serial)) → Prop where
  | top : Typ.isWellFormed ctx .TTop []
  | bottom : Typ.isWellFormed ctx .TBot []
  | literal : Typ.isWellFormed ctx .TLit []
  | and {left right : Typ serial} (first : left.isWellFormed ctx checks₁) (second : right.isWellFormed ctx checks₂) :
      Typ.isWellFormed ctx (.TAnd left right) (checks₁ ++ checks₂)
  | or {left right : Typ serial} (first : left.isWellFormed ctx checks₁) (second : right.isWellFormed ctx checks₂) :
      Typ.isWellFormed ctx (.TOr left right) (checks₁ ++ checks₂)
  | member {lower upper : Typ serial}
      (first : lower.isWellFormed ctx checks₁) (second : upper.isWellFormed ctx checks₂) :
      Typ.isWellFormed ctx (.TOnlyMember lower upper) (checks₁ ++ checks₂)
  | function {input : Typ serial} (domain : input.isWellFormed ctx checks₁)
      (codomain : Typ.isWellFormed (ctx.extend input) (output.apply .only) checks₂) :
      Typ.isWellFormed ctx (.TFn input output) (checks₁ ++ checks₂)
  | singleton {path : Pure serial} (formed : path.isWellFormed ctx bodies) :
      Typ.isWellFormed ctx (.TSingleton path) bodies
  | selection {path : Pure serial} (formed : path.isWellFormed ctx bodies) (member : path.exposesMember ctx 0) :
      Typ.isWellFormed ctx (.TOnlySelection path) bodies
  | later {typ : Typ serial} (formed : typ.isWellFormed ctx bodies) : Typ.isWellFormed ctx (.TLater typ) bodies

/-- Check explicit annotations before any widening, including those on literals embedded in types.
A function contributes its own body and any bodies nested in its signature. -/
inductive Pure.isWellFormed :
    {serial : Nat} → (ctx : CompilerCtx) → (path : Pure serial) →
    (bodies : List (Σ expected : CompilerTyp, Trm expected.serial)) → Prop where
  | variable {path : Pure serial} (bound : (path.lookup ctx).isSome) : path.isWellFormed ctx []
  | literal (repr : String) : Pure.isWellFormed ctx (.val (.lit repr)) []
  | function {input : Typ serial} (formed : Typ.isWellFormed ctx (.TFn input output) nested) :
      Pure.isWellFormed ctx (.val (.fn input output body))
        (⟨⟨serial + 1, output.apply .only, ctx.extend input⟩, body.apply .only⟩ :: nested)
  | primitiveFunction {output : Binded serial .typ} (formed : Typ.isWellFormed ctx (.TFn .TLit output) nested)
      (sound : output.isSatisfiedByPrimitive ctx op) :
      Pure.isWellFormed ctx (.val (.fnPrimitive output op)) nested
  | onlyTypeDefinition {typ : Typ serial} (formed : typ.isWellFormed ctx nested) :
      Pure.isWellFormed ctx (.val (.onlyTypeDef typ)) nested

end

/-- A compilation of the declarations reported by a derivation checks all annotations and
shares one list of scoped body obligations, including those nested in the annotations. -/
structure Compilation (declarations : List (Scoped (Val ·) CompilerCtx)) where
  bodies : List (Σ expected : CompilerTyp, Trm expected.serial)
  covers : ∀ declaration,
    declaration ∈ declarations →
      ∃ nested,
        Pure.isWellFormed declaration.captured (.val declaration.value) nested ∧ nested ⊆ bodies

/-- Each body must meet its own dependent output, declaratively at compilation and
semantically when interpreting the signatures. -/
def Compilation.satisfies {declarations} (compilation : Compilation declarations)
    (typed : {serial : Nat} → (term : Trm serial) → (expected : CompilerTyp) → Prop) : Prop :=
  ∀ request,
    request ∈ compilation.bodies → typed request.2 request.1

mutual

/-- Declarative term-typing judgment: `term.isTyped typ` derives type `typ` for term `term`.
`val result: Int = ((x: Int) => x)(42)`[^dot-iris]

[^dot-iris]: Corresponds to `typed` (`Γ t⊢ₜ e : T`) in `Blaisorblade/dot-iris` v1.0
(`theories/Dot/typing/typing.v`). -/
inductive Trm.isTyped : {serial : Nat} → (term : Trm serial) → (typ : CompilerTyp) → Prop where
  | pure {path : Pure serial} (pathTyped : path.isTyped typ uses)
      (compilation : Compilation uses) (checked : compilation.satisfies Trm.isTyped) :
      Trm.isTyped (.pure path) typ
  | apply {fn : Trm serial} {callee} (fnTyped : fn.isTyped callee)
      (call : callee.hasCallResult arg result) : Trm.isTyped (.apply fn arg) result

  | skip {term : Trm serial} (termTyped : term.isTyped ⟨serial, .TLater typ, ctx⟩) :
      Trm.isTyped (.skip term) ⟨serial, typ, ctx⟩
  | subsumption {term : Trm serial} (base : term.isTyped ⟨serial, source, ctx⟩)
      (subtype : source.isSubtype ctx target uses)
      (compilation : Compilation uses) (checked : compilation.satisfies Trm.isTyped) :
      term.isTyped ⟨serial, target, ctx⟩

/-- Declarative call-site typing judgment: `callee.hasCallResult arg result` assigns result type `result` to a call
on a callee of type `callee` with argument `arg`, supporting dependent instantiation, avoidance, and intersection/union
overloads without collapsing function intersections.
`def call[A, R](f: A => R, a: A): R = f(a)` -/
inductive CompilerTyp.hasCallResult :
    {serial : Nat} → (callee : CompilerTyp) → (arg : Trm serial) → (result : CompilerTyp) → Prop where
  | pure {path : Pure serial} {output : Binded serial .typ}
      (typed : path.isTyped ⟨serial, input, ctx⟩ uses)
      (compilation : Compilation uses) (checked : compilation.satisfies Trm.isTyped)
      (instantiates : output.instantiatesTo path typ) :
      (⟨serial, .TFn input output, ctx⟩ : CompilerTyp).hasCallResult (.pure path) ⟨serial, typ, ctx⟩
  | avoid {arg : Trm serial} (argTyped : arg.isTyped ⟨serial, typ, ctx⟩)
      (domain : typ.isSubtype ctx input uses₁)
      (widened : Typ.isSubtype (ctx.extend typ) (output.apply .only) wide uses₂)
      (compilation : Compilation (uses₁ ++ uses₂)) (checked : compilation.satisfies Trm.isTyped)
      (fresh : result.weakensTo wide) :
      (⟨serial, .TFn input output, ctx⟩ : CompilerTyp).hasCallResult arg ⟨serial, result, ctx⟩

  | subsumption {arg : Trm serial} {source : Typ serial} (subtype : source.isSubtype ctx target uses)
      (compilation : Compilation uses) (checked : compilation.satisfies Trm.isTyped)
      (call : (⟨serial, target, ctx⟩ : CompilerTyp).hasCallResult arg result) :
      (⟨serial, source, ctx⟩ : CompilerTyp).hasCallResult arg result

  | and {arg : Trm serial} (left : (⟨serial, typ₁, ctx⟩ : CompilerTyp).hasCallResult arg ⟨serial, result₁, ctx⟩)
      (right : (⟨serial, typ₂, ctx⟩ : CompilerTyp).hasCallResult arg ⟨serial, result₂, ctx⟩) :
      (⟨serial, .TAnd typ₁ typ₂, ctx⟩ : CompilerTyp).hasCallResult arg ⟨serial, .TAnd result₁ result₂, ctx⟩
  | or {arg : Trm serial} (left : (⟨serial, typ₁, ctx⟩ : CompilerTyp).hasCallResult arg ⟨serial, result₁, ctx⟩)
      (right : (⟨serial, typ₂, ctx⟩ : CompilerTyp).hasCallResult arg ⟨serial, result₂, ctx⟩) :
      (⟨serial, .TOr typ₁ typ₂, ctx⟩ : CompilerTyp).hasCallResult arg ⟨serial, .TOr result₁ result₂, ctx⟩

end

/-- Compare closures by declarative subtyping when they have the same depth and captured bindings. -/
instance : LE CompilerTyp where
  le source target :=
    ∃ typ uses,
      target = { source with value := typ } ∧ source.value.isSubtype source.captured typ uses

/-- Fundamental subtyping conjecture: declarative subtyping with compiled declarations implies semantic subtyping[^dot-iris].

[^dot-iris]: Corresponds to `fundamental_subtype` in `Blaisorblade/dot-iris` v1.0 (`theories/Dot/fundamental.v`). -/
def Typ.fundamentalSubtyping : Prop :=
  ∀ {serial ctx} {source target : Typ serial} {uses},
    source.isSubtype ctx target uses →
      ∀ compilation : Compilation uses,
        compilation.satisfies Trm.isTyped → source.isSemanticSubtype ctx target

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
