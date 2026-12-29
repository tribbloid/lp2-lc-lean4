import «Lp2lc».Active.DTLC.Serial.Infra

namespace Lp2lc.Active.DTLC

open Lp2lc.Active.Util

namespace AST

@[match_pattern] private abbrev bind := @Pre.Binder.mk

/-- Reindex type syntax structurally, opening binders through the supplied proxies.

The label is generalized to expose structural recursion on the indexed AST. Callers supply
only types and serial proxies; context reindexing does not consume inference fuel.
-/
def resolveType {P l} (self : Pre.AST P l) (get : ∀ index, P.I.getRefType index)
    (target : Nat := 0) : Typ target :=
  match self with
  | .TFn input (bind output) =>
    .TFn (resolveType input get target)
      (.mk (λ _ => resolveType (output (get P.Next.index)) get (target + 1)))
  | _ => .TLit

private def typeMatches {P l m} (self : Pre.AST P l) (other : Typ m)
    (get : ∀ index, P.I.getRefType index) : Bool :=
  match self, other with
  | .TLit, .TLit => true
  | .TFn input (bind output), .TFn otherInput otherOutput =>
    typeMatches input otherInput get &&
      typeMatches (output (get P.Next.index)) (otherOutput.apply .only) get
  | _, _ => false

/-- Structural type equality, comparing output binders at their sole serial proxies. -/
def sameType {n m} (self : Typ n) (other : Typ m) : Rec Bool := λ fuel =>
  match fuel with
  | 0 => .outOfFuel
  | _ + 1 => .yield (typeMatches self other (λ _ => .only))

def functionType {n m} (input : Typ n) (output : Typ m) : Typ :=
  .TFn (resolveType input (λ _ => .only)) (.mk (λ _ => resolveType output (λ _ => .only) 1))

/-- Infer from runtime values and hypothetical parameter types, returning a context-zero type.
Primitive annotations determine their inferred types; evaluation checks their implementations.
-/
def infer {n} (self : Trm n) (bindings : CompilerBindings := .empty) : RecOpt Typ := λ fuel =>
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    match self with
    | .pure (.val value) =>
      match value with
      | .lit _ => .yield (some .TLit)
      | .fn input body =>
        (infer (body.apply .only) (bindings.set (n + 1) ⟨n, input, .empty⟩) fuel).map
          (Option.map (functionType input))
      | .fnPrimitive output _ =>
        .yield (some (functionType (.TLit : Typ n) (output.apply .only)))
    | .pure (.ref _ under) =>
      match bindings under.sourceIndex.down with
      | some (.inl ⟨_, typ, _⟩) => .yield (some (resolveType typ (λ _ => .only)))
      | some (.inr ⟨_, value, captured⟩) => infer value.asTrm captured fuel
      | none => .yield none
    | .apply fn arg =>
      match infer fn bindings fuel, infer arg bindings fuel with
      | .yield (some (.TFn input output)), .yield (some argType) =>
        (argType.sameType input fuel).flatMap (λ accepted =>
          if accepted then .yield (some (resolveType (output.apply .only) (λ _ => .only)))
          else .yield none)
      | .yield _, .yield _ => .yield none
      | _, _ => .outOfFuel

def semType {n} (self : Trm n) (bindings : CompilerBindings) (fuel : Nat) (typ : Typ) : Prop :=
  self.infer bindings fuel = .yield (some typ)

def preservesType (source target : RecOpt Typ) : Prop :=
  ∀ {fuel typ},
    source fuel = .yield (some typ) →
      ∃ targetFuel,
        target targetFuel = .yield (some typ)

/-- An entry fits a type when either its hypothetical type or its captured value infers that type. -/
def entryFits (entry : Option (CompilerTyp ⊕ ExeVal)) (typ : Typ) : Prop :=
  ∃ fuel,
    (match entry with
    | some (.inr ⟨_, value, captured⟩) => infer value.asTrm captured fuel
    | some (.inl ⟨_, input, _⟩) => .yield (some (resolveType input (λ _ => .only)))
    | none => .yield none) = .yield (some typ)

def hasType {n} (value : ExeVal) (expected : Typ n) : Rec Bool := λ fuel =>
  (value.value.asTrm.infer value.captured fuel).flatMap (λ
    | some actual => actual.sameType expected fuel
    | none => .yield false)

namespace Conjecture

/-- Reindexing a type twice has the same result as reindexing it directly. -/
def resolveTypeResolve : Prop :=
  ∀ {P l} (self : Pre.AST P l) (get : ∀ index, P.I.getRefType index) (middle target : Nat),
    resolveType (resolveType self get middle) (λ _ => .only) target = resolveType self get target

/-- Inference always returns types already normalized to context zero. -/
def inferNormalized : Prop :=
  ∀ {n} {fuel} {typ} {entries} {trm : Trm n},
    infer trm entries fuel = .yield (some typ) → resolveType typ (λ _ => .only) = typ

/-- Successful application inference exposes the callee and argument evidence. -/
def inferApplySuccess : Prop :=
  ∀ {n} {fuel} {typ} {entries} {fn arg : Trm n},
    infer (.apply fn arg) entries (fuel + 1) = .yield (some typ) →
      ∃ input output,
        infer fn entries fuel = .yield (some (.TFn input output)) ∧
        infer arg entries fuel = .yield (some input) ∧
        typ = resolveType (output.apply .only) (λ _ => .only)

/-- Successful lambda inference exposes its body type and canonical function type. -/
def inferFnSuccess : Prop :=
  ∀ {n} {fuel} {typ} {entries} {input} {body},
    infer (.pure (.val (.fn input body))) entries (fuel + 1) = .yield (some typ) →
      ∃ output,
        infer (body.apply .only) (entries.set (n + 1) ⟨n, input, .empty⟩) fuel =
          .yield (some output) ∧ typ = functionType input output

/-- Replacing hypothetical entries by inferable runtime values preserves inference. -/
def inferReplace : Prop :=
  ∀ {n} {trm : Trm n} {source target},
    (∀ index typ,
      entryFits (source index) typ → entryFits (target index) typ) →
      preservesType (infer trm source) (infer trm target)

/-- A completed runtime type check gives exact inference evidence for the normalized annotation. -/
def hasTypeSound : Prop :=
  ∀ {n} {fuel} {value} {expected : Typ n},
    hasType value expected fuel = .yield true →
      value.value.asTrm.infer value.captured fuel =
        .yield (some (resolveType expected (λ _ => .only)))

end Conjecture

end AST

end Lp2lc.Active.DTLC
