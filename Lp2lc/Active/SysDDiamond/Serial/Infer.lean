import «Lp2lc».Active.SysDDiamond.Serial.Infra

namespace Lp2lc.Active.SysDDiamond

open Lp2lc.Active.Util

private def andThen {T R : Type 2} (result : Rec.Outcome (Option T))
    (next : (value : T) → Rec.Outcome (Option R)) : Rec.Outcome (Option R) :=
  result.flatMap (λ
    | some value => next value
    | none => .yield none)

private def lattice {n} (union : Bool) (left right : Typ n) : Typ n :=
  if union then .TOr left right else .TAnd left right

/-- In a union both branches must contribute. For an intersection keep every contributing branch. -/
private def mergeResults {T : Type 2} (union : Bool) (merge : (left right : T) → T)
    (left right : Rec.Outcome (Option T)) : Rec.Outcome (Option T) :=
  match left, right with
  | .yield (some left), .yield (some right) => .yield (some (merge left right))
  | .yield none, result
  | result, .yield none => if union then .yield none else result
  | _, _ => .outOfFuel

namespace CompilerTyp

variable (self : CompilerTyp)

mutual

private def scopeIndex (self : CompilerTyp) : Nat :=
  match self with
  | ⟨index, _, captured⟩ => max index (bindingIndex captured)
termination_by sizeOf self

private def bindingIndex (entries : NatBindings CompilerTyp) : Nat :=
  match entries with
  | .empty => 0
  | .set previous index typ => max index (max typ.scopeIndex (bindingIndex previous))
termination_by sizeOf entries

end

/-- Fresh identities must avoid both lexical slots and recursively captured substitutions. -/
private def freshIndex (index : Nat) (captured context : NatBindings CompilerTyp) (extra : Nat) : Nat :=
  max (max index (bindingIndex captured)) (max (bindingIndex context) extra) + 1

/-- An exact member preserves a reference through substitution. -/
private def memberAlias (index : Nat) : CompilerTyp :=
  let selected : Typ index := .TOnlySelection (.ref IndexEncoding.SerialProxy.only .same)
  ⟨index, .TOnlyMember selected selected, .empty⟩

/-- Each operand keeps its own scope when the two types come from different closures. -/
private def mergeTypes (union : Bool) (left right : CompilerTyp) : CompilerTyp :=
  let exact (typ : CompilerTyp) := { typ with value := .TOnlyMember typ.value typ.value }
  let source : Parameters := { B := String, I := .Serial, index := ⟨0⟩ }
  ⟨1, lattice union (.TOnlySelection (.ref (P' := source) .only (.lower .same)))
    (.TOnlySelection (.ref IndexEncoding.SerialProxy.only .same)),
    (NatBindings.empty.set 0 (exact left)).set 1 (exact right)⟩

private def instantiate (replacement : CompilerTyp) : CompilerTyp :=
  { self with captured := self.captured.set self.n replacement }

/-- A conclusive operand can settle a conjunction or disjunction despite insufficient fuel on the other side. -/
private def combine (shortCircuit : Bool) (left : Rec.Outcome Bool) (right : Unit → Rec.Outcome Bool) :
    Rec.Outcome Bool :=
  match left with
  | .yield value => if value == shortCircuit then left else right ()
  | .outOfFuel =>
    match right () with
    | .yield value => if value == shortCircuit then .yield value else .outOfFuel
    | .outOfFuel => .outOfFuel

private def isBottomInterval (lower upper : CompilerTyp) : Bool :=
  match lower.value, upper.value with
  | .TTop, .TBot => true
  | _, _ => false

section variable (context : NatBindings CompilerTyp)

mutual

private def memberBounds (self : CompilerTyp) : RecOpt (CompilerTyp × CompilerTyp) := λ fuel =>
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    let merge (union : Bool) (left right : Typ self.n) :=
      mergeResults union (λ left right =>
        let (l₁, u₁) := left
        let (l₂, u₂) := right
        if isBottomInterval l₁ u₁ then (if union then right else left)
        else if isBottomInterval l₂ u₂ then (if union then left else right)
        else (mergeTypes (!union) l₁ l₂, mergeTypes union u₁ u₂))
        (memberBounds { self with value := left } fuel)
        (memberBounds { self with value := right } fuel)
    match self.value with
    | .TOnlyMember lower upper => .yield (some ({ self with value := lower }, { self with value := upper }))
    | .TBot => .yield (some ({ self with value := .TTop }, self))
    | .TOnlySelection value =>
      andThen (selectionBounds value self.captured fuel) (λ (_, upper) => memberBounds upper fuel)
    | .TAnd left right => merge false left right
    | .TOr left right => merge true left right
    | _ => .yield none

private def selectionBounds {n} (value : Pure n) (captured : NatBindings CompilerTyp) :
    RecOpt (CompilerTyp × CompilerTyp) := λ fuel =>
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    match value with
    | .val (.onlyTypeDef typ) => .yield (some (⟨n, typ, captured⟩, ⟨n, typ, captured⟩))
    | .ref _ under =>
      match (captured under.sourceIndex.down).orElse (λ _ => context under.sourceIndex.down) with
      | some typ => memberBounds typ fuel
      | none => .yield none
    | _ => .yield none

end

/-- Use the same branch acceptance for a call and for comparison against a function type. -/
private def applyFnType {T : Type 2} (self : CompilerTyp)
    (apply : (input output : CompilerTyp) → Rec.Outcome (Option T))
    (merge : (union : Bool) → (left right : T) → T) (bottom : T) : RecOpt T := λ fuel =>
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    let branch (value : Typ self.n) := applyFnType { self with value := value } apply merge bottom fuel
    match self.value with
    | .TBot => .yield (some bottom)
    | .TFn input output => apply { self with value := input } ⟨self.n + 1, output.apply .only, self.captured⟩
    | .TOnlySelection value =>
      andThen (selectionBounds context value self.captured fuel) (λ (_, upper) => applyFnType upper apply merge bottom fuel)
    | .TAnd left right => mergeResults false (merge false) (branch left) (branch right)
    | .TOr left right => mergeResults true (merge true) (branch left) (branch right)
    | _ => .yield none

/-- Expose a source union or target intersection through nested lattice syntax and selection bounds. -/
private def splitLattice (self : CompilerTyp) (union : Bool)
    (check : (left right : CompilerTyp) → Rec.Outcome Bool) : Rec Bool := λ fuel =>
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    let split (headUnion : Bool) (left right : Typ self.n) :=
      let left := { self with value := left }
      let right := { self with value := right }
      if union == headUnion then check left right else
        let distribute (part other : CompilerTyp) :=
          splitLattice part union
            (λ first second => check (mergeTypes headUnion first other) (mergeTypes headUnion second other)) fuel
        combine true (distribute left right) (λ _ => distribute right left)
    match self.value with
    | .TOr left right => split true left right
    | .TAnd left right => split false left right
    | .TOnlySelection value =>
      (selectionBounds context value self.captured fuel).flatMap (λ
        | some (lower, upper) => splitLattice (if union then upper else lower) union check fuel
        | none => .yield false)
    | _ => .yield false

end

private def subtypeWith (self upper : CompilerTyp) (context bounds : NatBindings CompilerTyp) : Rec Bool := λ fuel =>
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    -- Lattice and selection steps retain the candidate scope of the current composition.
    let compare (left right : CompilerTyp) (candidates : NatBindings CompilerTyp := bounds) :=
      subtypeWith left right context candidates fuel
    let compareLeft (left right : CompilerTyp) :=
      combine false (compare left upper) (λ _ => compare right upper)
    let compareRight (left right : CompilerTyp) :=
      combine false (compare self left) (λ _ => compare self right)
    let follow {n} (value : Pure n) (captured : NatBindings CompilerTyp) (widen : Bool) :=
      (selectionBounds context value captured fuel).flatMap (λ
        | some (lower, bound) => if widen then compare bound upper else compare self lower
        | none => .yield false)
    let compareMember (lower upperBound : Typ upper.n) :=
      (self.memberBounds context fuel).flatMap (λ
        | some (sourceLower, sourceUpper) =>
          let lower := { upper with value := lower }
          let upperBound := { upper with value := upperBound }
          combine false (compare sourceLower sourceUpper context) (λ _ =>
            combine false (compare lower upperBound context) (λ _ =>
              combine false (compare lower sourceLower context) (λ _ => compare sourceUpper upperBound context)))
        | none => .yield false)
    let compareFunction (input : Typ upper.n) (output : Binder upper.n .typ) :=
      let input := { upper with value := input }
      let fresh := freshIndex self.n self.captured context upper.scopeIndex
      let alias := memberAlias fresh
      let target := instantiate ⟨upper.n + 1, output.apply .only, upper.captured⟩ alias
      let apply (domain body : CompilerTyp) :=
        (compare input domain context).map (λ accepted => if accepted then some (body.instantiate alias) else none)
      (self.applyFnType context apply mergeTypes ⟨0, .TBot, .empty⟩ fuel).flatMap (λ
        | some body =>
          let context := context.set fresh input
          subtypeWith body target context context fuel
        | none => .yield false)
    let viaSides (_ : Unit) :=
      let left :=
        match self.value with
        | .TAnd left right =>
          combine true (compare { self with value := left } upper) (λ _ =>
            combine true (compare { self with value := right } upper) (λ _ =>
              self.splitLattice context true compareLeft fuel))
        | .TOnlySelection value => follow value self.captured true
        | _ => .yield false
      combine true left (λ _ =>
        match upper.value with
        | .TOr left right =>
          combine true (compare self { upper with value := left }) (λ _ =>
            combine true (compare self { upper with value := right }) (λ _ =>
              upper.splitLattice context false compareRight fuel))
        | .TOnlySelection value => follow value upper.captured false
        | _ => .yield false)
    let direct :=
      match self.value, upper.value with
      | .TBot, _ => .yield true
      | _, .TTop => .yield true
      | .TLit, .TLit => .yield true
      | .TOr left right, _ =>
        compareLeft { self with value := left } { self with value := right }
      | _, .TAnd left right =>
        compareRight { upper with value := left } { upper with value := right }
      | .TOnlyMember _ _, .TOnlyMember lower bound => compareMember lower bound
      | .TAnd _ _, .TOnlyMember lower bound => combine true (compareMember lower bound) viaSides
      | .TFn _ _, .TFn input output => compareFunction input output
      | .TAnd _ _, .TFn input output => combine true (compareFunction input output) viaSides
      | .TOnlySelection (.ref _ left), .TOnlySelection (.ref _ right) =>
        let index := left.sourceIndex.down
        if index == right.sourceIndex.down && (self.captured index).isNone &&
            (upper.captured index).isNone && (context index).isSome then .yield true
        else viaSides ()
      | _, _ => viaSides ()
    -- A composition can split at its newest bound and use older bounds on either side.
    let rec compose (candidates : NatBindings CompilerTyp) : Rec.Outcome Bool :=
      match candidates with
      | .empty => .yield false
      | .set previous index entry =>
        let via := (((context index).getD entry).memberBounds context fuel).flatMap (λ
          | some (⟨_, .TBot, _⟩, _)
          | some (_, ⟨_, .TTop, _⟩)
          | none => .yield false
          | some (lower, bound) =>
            -- The synthetic interval of bottom is available through selections.
            if isBottomInterval lower bound then .yield false
            else combine false (compare self lower previous) (λ _ => compare bound upper previous))
        combine true via (λ _ => compose previous)
    combine true direct (λ _ => compose bounds)

/-- Fuel-bounded subtyping with distributivity and composition through visible member bounds.
A negative result records nonacceptance by this search. -/
def subtype (upper : CompilerTyp) (context : NatBindings CompilerTyp := .empty) : Rec Bool := λ fuel => Id.run do
  for attempt in [1:fuel + 1] do
    if let .yield accepted := subtypeWith self upper context context attempt then
      return .yield accepted
  return .outOfFuel

/-- Bottom supplies synthetic selection bounds. A meet already below bottom has no interval to inhabit. -/
private def validBounds (context : NatBindings CompilerTyp) : Rec Bool := λ fuel =>
  let valid := (self.memberBounds context fuel).flatMap (λ
    | some (lower, upper) => lower.subtype upper context fuel
    | none => .yield true)
  match self.value with
  | .TAnd _ _ => combine true valid (λ _ => self.subtype { self with value := .TBot } context fuel)
  | _ => valid

end CompilerTyp

namespace AST

/-- Reconstruct a reference only when its source index exists in the target lexical context. -/
private def reference (target index : Nat) : Option (Pure target) :=
  match target with
  | 0 => if index == 0 then some (.ref IndexEncoding.SerialProxy.only .same) else none
  | target + 1 =>
    if index == target + 1 then some (.ref IndexEncoding.SerialProxy.only .same) else
      match reference target index with
      | some (.ref carrier under) => some (.ref carrier (.lower under))
      | _ => none

@[match_pattern] private abbrev bind := @Pre.Binder.mk

/-- Re-express a type in the caller's context. The optional slot identifies the computed argument
whose selections require variance-directed avoidance. Following a captured type enters its own
scope and clears that slot. -/
private def quoteType (self : CompilerTyp) (imports : Option ExeBindings)
    (context : NatBindings CompilerTyp) (target : Nat) (names : Nat → Nat)
    (targetCaptures : NatBindings CompilerTyp) (fuel : Nat) (avoiding : Option Nat := none) :
    Rec.Outcome (Option (Typ target)) :=
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    let follow (self : CompilerTyp) (imports : Option ExeBindings) (context : NatBindings CompilerTyp)
        (target : Nat) (names : Nat → Nat) (targetCaptures : NatBindings CompilerTyp) :=
      quoteType self imports context target names targetCaptures fuel
    let validate {target} (value : Typ target) (context targetCaptures : NatBindings CompilerTyp) (covariant : Bool) :=
      (CompilerTyp.validBounds ⟨target, value, targetCaptures⟩ context fuel).map (λ accepted =>
        if accepted then some value else if avoiding.isSome && !covariant then some .TBot else none)
    let rec visit {P l} (node : Pre.AST P l) (get : ∀ index, P.I.getTRef index)
        (encoding : P.I = .Serial) (captured context : NatBindings CompilerTyp)
        (target : Nat) (names : Nat → Nat) (targetCaptures : NatBindings CompilerTyp) (covariant : Bool) :
        Rec.Outcome (Option (Typ target)) :=
      match node with
      | .TTop => .yield (some .TTop)
      | .TBot => .yield (some .TBot)
      | .TLit => .yield (some .TLit)
      | .TAnd left right =>
        andThen (visit left get encoding captured context target names targetCaptures covariant) (λ left =>
          andThen (visit right get encoding captured context target names targetCaptures covariant) (λ right =>
            validate (.TAnd left right) context targetCaptures covariant))
      | .TOr left right =>
        andThen (visit left get encoding captured context target names targetCaptures covariant) (λ left =>
          (visit right get encoding captured context target names targetCaptures covariant).map
            (Option.map (.TOr left)))
      | .TOnlyMember lower upper =>
        andThen (visit lower get encoding captured context target names targetCaptures (!covariant)) (λ lower =>
          andThen (visit upper get encoding captured context target names targetCaptures covariant) (λ upper =>
            validate (.TOnlyMember lower upper) context targetCaptures covariant))
      | .TFn input (bind output) =>
        andThen (visit input get encoding captured context target names targetCaptures (!covariant)) (λ input =>
          let n := (encoding ▸ P.index).down
          let fresh := CompilerTyp.freshIndex n captured context (max target (CompilerTyp.bindingIndex targetCaptures))
          let alias := CompilerTyp.memberAlias fresh
          (visit (output (get P.Next.index)) get encoding (captured.set (n + 1) alias)
            (context.set fresh ⟨target, input, targetCaptures⟩) (target + 1)
            (λ index => if index == fresh then target + 1 else names index)
            (targetCaptures.set (target + 1) alias) covariant).map
              (Option.map (λ output => .TFn input (.mk (λ _ => output)))))
      | .TOnlySelection (.val (.onlyTypeDef typ)) =>
        visit typ get encoding captured context target names targetCaptures covariant
      | .TOnlySelection (.ref _ under) =>
        let index := (encoding ▸ under.sourceIndex).down
        match captured index with
        | some typ =>
          andThen (typ.memberBounds context fuel) (λ (lower, upper) =>
            if avoiding == some index then
              follow (if covariant then upper else lower) none context target names targetCaptures
            else
              let exact := CompilerTyp.combine false (lower.subtype upper context fuel)
                (λ _ => upper.subtype lower context fuel)
              exact.flatMap (λ accepted =>
                if accepted then follow upper none context target names targetCaptures else .yield none))
        | none =>
          match imports with
          | some bindings =>
            match bindings index with
            | some value => follow ⟨value.n, .TOnlySelection (.val value.value), .empty⟩ (some value.captured)
                context target names targetCaptures
            | none => .yield none
          | none =>
            match context index with
            | some typ => andThen (typ.memberBounds context fuel) (λ _ =>
                .yield ((reference target (names index)).map .TOnlySelection))
            | none => .yield none
      | _ => .yield none
    visit self.value (λ _ => .only) rfl self.captured context target names targetCaptures true

/-- Hypothetical variables shadow runtime imports in the annotation's own scope. -/
private def captureAliases (entries : NatBindings CompilerTyp) : NatBindings CompilerTyp :=
  match entries with
  | .empty => .empty
  | .set previous index _ => (captureAliases previous).set index (CompilerTyp.memberAlias index)

variable {n}

private def resolveType (self : Typ n) (bindings : CompilerBindings) : RecOpt (Typ n) := λ fuel =>
  quoteType ⟨n, self, captureAliases bindings.types⟩ (some bindings.runtime) bindings.types n id .empty fuel

/-- Infer from runtime imports and hypothetical types.
Primitive result annotations are inferred here. Evaluation validates the implementations. -/
def infer {n} (self : Trm n) (bindings : CompilerBindings := .empty) : RecOpt CompilerTyp := λ fuel =>
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    let bottom : CompilerTyp := ⟨n, .TBot, .empty⟩
    let result (typ : Typ n) : CompilerTyp := ⟨n, typ, .empty⟩
    match self with
    | .pure (.val value) =>
      match value with
      | .lit _ => .yield (some (result .TLit))
      | .onlyTypeDef typ =>
        (resolveType typ bindings (fuel + 1)).map (Option.map (λ typ => result (.TOnlyMember typ typ)))
      | .fn input body =>
        andThen (resolveType input bindings (fuel + 1)) (λ input =>
          let entries := bindings.set (n + 1) (result input)
          andThen (infer (body.apply .only) entries fuel) (λ output =>
            (quoteType output none entries.types (n + 1) id .empty (fuel + 1)).map
              (Option.map (λ output => result (.TFn input (.mk (λ _ => output)))))))
      | .fnPrimitive output _ =>
        (resolveType (output.apply .only) (bindings.set (n + 1) (result .TLit)) (fuel + 1)).map
          (Option.map (λ output => result (.TFn .TLit (.mk (λ _ => output)))))
    | .pure (.ref _ under) =>
      let found :=
        match bindings under.sourceIndex.down with
        | some (.inl typ) => .yield (some typ)
        | some (.inr value) => infer value.value.asTrm value.captured fuel
        | none => .yield none
      andThen found (λ typ =>
        (quoteType typ none bindings.types n id .empty (fuel + 1)).map (Option.map result))
    | .apply fn arg =>
      andThen (infer fn bindings fuel) (λ fnType =>
        andThen (infer arg bindings fuel) (λ argType =>
          let isBottom := argType.subtype bottom bindings.types fuel
          let (replacement, impure) :=
            match arg with
            | .pure (.ref _ under) =>
              let index := under.sourceIndex.down
              (if (bindings.types index).isSome then CompilerTyp.memberAlias index else argType, false)
            | .pure (.val _) => (argType, false)
            | .apply _ _ => (argType, true)
          -- The outer option records domain matching. A matching result can still fail quotation.
          let apply (input output : CompilerTyp) :=
            (argType.subtype input bindings.types fuel).map (λ accepted =>
              if accepted then
                some (isBottom.flatMap (λ isBottom =>
                  if isBottom then .yield (some .TBot) else
                    quoteType (output.instantiate replacement) none bindings.types n id .empty
                      (fuel + 1) (if impure then some output.n else none)))
              else none)
          let merge (union : Bool) (left right : Rec.Outcome (Option (Typ n))) :=
            match left, right with
            | .yield none, _
            | _, .yield none => .yield none
            | .yield (some left), .yield (some right) =>
              let typ := lattice union left right
              if union then .yield (some typ) else
                ((result typ).validBounds bindings.types fuel).map (λ accepted => if accepted then some typ else none)
            | _, _ => .outOfFuel
          andThen (fnType.applyFnType bindings.types apply merge (.yield (some .TBot)) fuel)
            (λ output => output.map (Option.map result))))

def semType (self : Trm n) (bindings : CompilerBindings) (fuel : Nat) (typ : CompilerTyp) : Prop :=
  self.infer bindings fuel = .yield (some typ)

end AST

end Lp2lc.Active.SysDDiamond
