import «Lp2lc».Active.STLC.Serial.Infra
namespace Lp2lc.Active.STLC
open Lp2lc.Active.Util

namespace AST
variable {P : Parameters}

/-- Current STLC subtyping coincides with structural type equality. -/
local instance typLE : LE (Pre.AST P .typ) := ⟨Eq⟩

/-- Decides structural subtyping by source type equality for every carrier. -/
@[instance_reducible]
local instance typDecidableLE : DecidableLE (Pre.AST P .typ)
  | .TLit, .TLit => isTrue rfl
  | .TLit, .TFn _ _
  | .TFn _ _, .TLit => isFalse (λ equality => nomatch equality)
  | .TFn a b, .TFn c d =>
    @decidable_of_iff' _ _ (Pre.AST.TFn.injEq a b c d).to_iff
      (@instDecidableAnd _ _ (typDecidableLE a c) (typDecidableLE b d))

/-- Infer using runtime values or hypothetical types, resolving runtime values in their captured environments. -/
def infer {n} (self : Trm n) (bindings : CompilerBindings := .empty) : RecOpt Typ := λ fuel =>
  match fuel, self with
  | 0, _ => .outOfFuel
  | _ + 1, .pure (.val (.lit _)) => .yield (some .TLit)
  | fuel + 1, .pure (.val (.fn tIn body)) =>
    (infer (body.apply .only)
      (bindings.set (n + 1) ⟨n, tIn, .empty⟩) fuel).map (Option.map (.TFn (resolveType tIn)))
  | fuel + 1, .pure (.ref _ under) =>
    match bindings under.sourceIndex.down with
    | some (.inl ⟨_, typ, _⟩) => .yield (some typ.resolveType)
    | some (.inr ⟨_, value, captured⟩) => infer value.asTrm captured fuel
    | none => .yield none
  | fuel + 1, .apply fn arg =>
    match infer fn bindings fuel, infer arg bindings fuel with
    | .yield (some (.TFn tIn tOut)), .yield (some argTyp) =>
      .yield (if argTyp ≤ tIn then some tOut else none)
    | .yield _, .yield _ => .yield none
    | _, _ => .outOfFuel
  | _ + 1, .pure (.val (.fnPrimitive tOut _)) => .yield (some (.TFn .TLit (resolveType tOut)))

def semType {n} (self : Trm n) (bindings : CompilerBindings) (fuel : Nat) (typ: Typ) :=
  self.infer bindings fuel = .yield (.some typ)

def preservesType (source target : RecOpt Typ) : Prop :=
  ∀ {fuel typ},
    source fuel = .yield (some typ) →
      ∃ targetFuel,
        target targetFuel = .yield (some typ)

def entryFits (entry : Option (CompilerTyp ⊕ ExeVal)) (typ : Typ) : Prop :=
  ∃ fuel,
    (match entry with
    | some (.inr ⟨_, value, captured⟩) => infer value.asTrm captured fuel
    | some (.inl ⟨_, input, _⟩) => .yield (some (resolveType input))
    | none => .yield none) = .yield (some typ)

namespace Conjecture

/-- Every completed inference result, including rejection, is preserved when fuel increases. -/
def termInferMonotone : Prop :=
  ∀ {n} (trm : Trm n) (bindings : CompilerBindings),
    (infer trm bindings).Monotone

/-- Recover the matching function and argument types from successful application inference. -/
def inferApplySuccess : Prop :=
  ∀ {n} {fuel} {typ} {entries} {fn arg : Trm n},
    infer (.apply fn arg) entries (fuel + 1) = .yield (some typ) →
      ∃ input,
        infer fn entries fuel = .yield (some (.TFn input typ)) ∧
          infer arg entries fuel = .yield (some input)

/-- Recover the body type and the inferred arrow from successful lambda inference. -/
def inferFnSuccess : Prop :=
  ∀ {n} {fuel} {typ} {entries} {annotation} {body},
    infer (.pure (.val (.fn annotation body))) entries (fuel + 1) = .yield (some typ) →
      let input := resolveType annotation
      ∃ output,
        infer (body.apply .only)
            (entries.set (n + 1) ⟨n, annotation, .empty⟩) fuel = .yield (some output) ∧
          typ = .TFn input output

/-- Replacing hypothetical entries by inferable runtime values preserves inference. -/
def inferReplace : Prop :=
  ∀ {n} {trm : Trm n} {source target},
    (∀ index typ,
      entryFits (source index) typ → entryFits (target index) typ) →
      preservesType (infer trm source) (infer trm target)

end Conjecture

end AST
end Lp2lc.Active.STLC
