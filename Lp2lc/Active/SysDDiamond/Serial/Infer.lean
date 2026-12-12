import «Lp2lc».Active.SysDDiamond.Serial.Infra

namespace Lp2lc.Active.SysDDiamond

open Lp2lc.Active.Util

private def andThen {T R : Type 2} (result : Rec.Outcome (Option T))
    (next : (value : T) → Rec.Outcome (Option R)) : Rec.Outcome (Option R) :=
  result.flatMap (λ
    | some value => next value
    | none => .yield none)

private def lattice {n} (union : Bool) (left right : Typ n) : Typ n :=
  match left, right with
  | .TLit, .TLit => .TLit
  | _, _ => if union then .TOr left right else .TAnd left right

/-- In a union both branches must contribute. For an intersection keep every contributing branch. -/
private def mergeResults {T : Type 2} (union : Bool) (merge : (left right : T) → T)
    (left : Rec.Outcome (Option T)) (right : Unit → Rec.Outcome (Option T)) : Rec.Outcome (Option T) :=
  if let .yield none := left then
    if union then left else right ()
  else
    match left, right () with
    | .yield (some left), .yield (some right) => .yield (some (merge left right))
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

private def withDeclaredBounds {n} (value : Pure n) (captured bounds : NatBindings CompilerTyp)
    (check : (candidates : NatBindings CompilerTyp) → Rec.Outcome Bool) : Rec.Outcome Bool :=
  let declared := check .empty
  match value, bounds with
  | .ref _ under, .set _ _ _ =>
    if (captured under.sourceIndex.down).isNone then combine true declared (λ _ => check bounds) else declared
  | _, _ => declared

private def without (entries : NatBindings CompilerTyp) (target : Nat) : NatBindings CompilerTyp :=
  match entries with
  | .empty => .empty
  | .set previous index entry =>
    let previous := without previous target
    if index == target then previous else previous.set index entry

/-- Consume the chosen bound while retaining the lexical context for selections. -/
private def viaBounds {T : Type u} (context bounds : NatBindings CompilerTyp) (empty : T)
    (merge : (first : Rec.Outcome T) → (rest : Unit → Rec.Outcome T) → Rec.Outcome T)
    (member : (entry : CompilerTyp) → (remaining : NatBindings CompilerTyp) → Rec.Outcome (Option (CompilerTyp × CompilerTyp)))
    (use : (lower upper : CompilerTyp) → (remaining : NatBindings CompilerTyp) → Rec.Outcome T) : Rec.Outcome T :=
  let rec visit (candidates : NatBindings CompilerTyp) :=
    match candidates with
    | .empty => .yield empty
    | .set previous index entry =>
      let remaining := without bounds index
      let contribution := (member ((context index).getD entry) remaining).flatMap (λ
        | some (⟨_, .TBot, _⟩, _)
        | some (_, ⟨_, .TTop, _⟩)
        | none => .yield empty
        | some (lower, upper) => use lower upper remaining)
      merge contribution (λ _ => visit previous)
  visit bounds

-- Mutual recursion shares the universe of CompilerTyp.
private abbrev Subtyping := ULift.{2} Bool

mutual

/-- Project a member interval or a call result through the same lattice and subsumption rules. -/
private def project {T : Type 2} (self : CompilerTyp) (context bounds : NatBindings CompilerTyp)
    (head : (typ : CompilerTyp) → Rec.Outcome (Option T)) (merge : (union : Bool) → (left right : T) → T)
    (members : Bool) (fuel : Nat) : Rec.Outcome (Option T) :=
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    let visit (typ : CompilerTyp) (candidates : NatBindings CompilerTyp := bounds) :=
      project typ context candidates head merge members fuel
    let read (entry : CompilerTyp) (remaining : NatBindings CompilerTyp) := memberBounds entry context remaining fuel
    let intersect := mergeResults false (merge false)
    let direct (_ : Unit) :=
      let branch (value : Typ self.n) := visit { self with value := value }
      match self.value with
      | .TOnlySelection value =>
        andThen (selectionBounds value self.captured context bounds fuel) (λ (_, upper) => visit upper)
      | .TAnd left right => intersect (branch left) (λ _ => branch right)
      | .TOr left right => mergeResults true (merge true) (branch left) (λ _ => branch right)
      | _ => head self
    -- The first inherited interval needs an upper bound with members of its own.
    let seed := if !members then .yield true else
      viaBounds context bounds false (combine true) (λ entry _ => read entry .empty)
        (λ _ upper _ => (visit upper .empty).map Option.isSome)
    seed.flatMap (λ mayInherit => if !mayInherit then direct () else
      intersect (direct ()) (λ _ => viaBounds context bounds none intersect read (λ lower upper remaining =>
        -- The universal bottom interval supplies subtyping facts. Calls require a specific callee type.
        if !members && isBottomInterval lower upper then .yield none else
        andThen (visit upper remaining) (λ value =>
          (subtypeWith self lower context remaining fuel).map (λ accepted =>
            if accepted.down then some value else none)))))
termination_by (fuel, 0)

private def memberBounds (self : CompilerTyp) (context bounds : NatBindings CompilerTyp) :
    RecOpt (CompilerTyp × CompilerTyp) := λ fuel =>
  let head (typ : CompilerTyp) :=
    match typ.value with
    | .TOnlyMember lower upper => .yield (some ({ typ with value := lower }, { typ with value := upper }))
    | .TBot => .yield (some ({ typ with value := .TTop }, typ))
    | _ => .yield none
  let merge (union : Bool) (left right : CompilerTyp × CompilerTyp) :=
    let (l₁, u₁) := left
    let (l₂, u₂) := right
    if isBottomInterval l₁ u₁ then (if union then right else left)
    else if isBottomInterval l₂ u₂ then (if union then left else right)
    else (mergeTypes (!union) l₁ l₂, mergeTypes union u₁ u₂)
  project self context bounds head merge true fuel
termination_by fuel => (fuel, 1)

private def selectionBounds {n} (value : Pure n) (captured context bounds : NatBindings CompilerTyp) :
    RecOpt (CompilerTyp × CompilerTyp) := λ fuel =>
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    match value with
    | .val (.onlyTypeDef typ) => .yield (some (⟨n, typ, captured⟩, ⟨n, typ, captured⟩))
    | .ref _ under =>
      let index := under.sourceIndex.down
      -- Captured aliases encode substitutions, including the operands of mergeTypes.
      match captured index with
      | some typ => memberBounds typ context .empty fuel
      | none =>
        match context index with
        | some typ => memberBounds typ context bounds fuel
        | none => .yield none
    | _ => .yield none
termination_by fuel => (fuel, 0)

/-- Use the same branch acceptance for a call and for comparison against a function type. -/
private def applyFnType {T : Type 2} (self : CompilerTyp) (context bounds : NatBindings CompilerTyp)
    (apply : (input output : CompilerTyp) → Rec.Outcome (Option T))
    (merge : (union : Bool) → (left right : T) → T) (bottom : T) : RecOpt T := λ fuel =>
  let head (typ : CompilerTyp) :=
    match typ.value with
    | .TBot => .yield (some bottom)
    | .TFn input output => apply { typ with value := input } ⟨typ.n + 1, output.apply .only, typ.captured⟩
    | _ => .yield none
  project self context bounds head merge false fuel
termination_by fuel => (fuel, 1)

/-- Expose a source union or target intersection through nested lattice syntax and selection bounds. -/
private def splitLattice (self : CompilerTyp) (context bounds : NatBindings CompilerTyp) (union : Bool)
    (check : (left right : CompilerTyp) → Rec.Outcome Bool) : Rec Subtyping := λ fuel =>
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    let split (headUnion : Bool) (left right : Typ self.n) :=
      let left := { self with value := left }
      let right := { self with value := right }
      if union == headUnion then check left right else
        let distribute (part other : CompilerTyp) :=
          splitLattice part context bounds union
            (λ first second => check (mergeTypes headUnion first other) (mergeTypes headUnion second other)) fuel
        combine true ((distribute left right).map ULift.down) (λ _ => (distribute right left).map ULift.down)
    match self.value with
    | .TOr left right => (split true left right).map ULift.up
    | .TAnd left right => (split false left right).map ULift.up
    | .TOnlySelection value =>
      (withDeclaredBounds value self.captured bounds (λ candidates =>
        (selectionBounds value self.captured context candidates fuel).flatMap (λ
          | some (lower, upper) =>
            (splitLattice (if union then upper else lower) context bounds union check fuel).map ULift.down
          | none => .yield false))).map ULift.up
    | _ => .yield ⟨false⟩
termination_by fuel => (fuel, 0)

private def subtypeWith (self upper : CompilerTyp) (context bounds : NatBindings CompilerTyp) :
    Rec Subtyping := λ fuel =>
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    -- Lattice and selection steps retain the candidate scope of the current composition.
    let compare (left right : CompilerTyp) (candidates : NatBindings CompilerTyp := bounds) :=
      (subtypeWith left right context candidates fuel).map ULift.down
    let compareLeft (left right : CompilerTyp) :=
      combine false (compare left upper) (λ _ => compare right upper)
    let compareRight (left right : CompilerTyp) :=
      combine false (compare self left) (λ _ => compare self right)
    let follow {n} (value : Pure n) (captured : NatBindings CompilerTyp) (widen : Bool) :=
      withDeclaredBounds value captured bounds (λ candidates =>
        (selectionBounds value captured context candidates fuel).flatMap (λ
          | some (lower, bound) => if widen then compare bound upper else compare self lower
          | none => .yield false))
    -- Structural subgoals start a new comparison with all lexical assumptions.
    let compareMember (lower upperBound : Typ upper.n) :=
      (self.memberBounds context .empty fuel).flatMap (λ
        | some (sourceLower, sourceUpper) =>
          combine false (compare { upper with value := lower } sourceLower context)
            (λ _ => compare sourceUpper { upper with value := upperBound } context)
        | none => .yield false)
    let compareFunction (input : Typ upper.n) (output : Binder upper.n .typ) :=
      let input := { upper with value := input }
      let fresh := freshIndex self.n self.captured context upper.scopeIndex
      let alias := memberAlias fresh
      let target := instantiate ⟨upper.n + 1, output.apply .only, upper.captured⟩ alias
      let apply (domain body : CompilerTyp) :=
        (compare input domain context).map (λ accepted => if accepted then some (body.instantiate alias) else none)
      (self.applyFnType context .empty apply mergeTypes ⟨0, .TBot, .empty⟩ fuel).flatMap (λ
        | some body =>
          let context := context.set fresh input
          (subtypeWith body target context context fuel).map ULift.down
        | none => .yield false)
    let viaSides (_ : Unit) :=
      let left :=
        match self.value with
        | .TAnd left right =>
          combine true (compare { self with value := left } upper) (λ _ =>
            combine true (compare { self with value := right } upper) (λ _ =>
              (self.splitLattice context bounds true compareLeft fuel).map ULift.down))
        | .TOnlySelection value => follow value self.captured true
        | _ => .yield false
      combine true left (λ _ =>
        match upper.value with
        | .TOr left right =>
          combine true (compare self { upper with value := left }) (λ _ =>
            combine true (compare self { upper with value := right }) (λ _ =>
              (upper.splitLattice context bounds false compareRight fuel).map ULift.down))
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
    -- Retain the source when composing with a bound so lattice branches can use both.
    let compose (_ : Unit) := viaBounds context bounds false (combine true)
      (λ entry remaining => memberBounds entry context remaining fuel) (λ lower bound remaining =>
        combine false (compare self lower remaining) (λ _ => compare (mergeTypes false self bound) upper remaining))
    (combine true direct compose).map ULift.up
termination_by fuel => (fuel, 0)

end

/-- Search positive heads only. Exhausting the search leaves bottom possible. -/
private def noBottom (self : CompilerTyp) (context : NatBindings CompilerTyp) (fuel : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    let visit (value : Typ self.n) := noBottom { self with value := value } context fuel
    match self.value with
    | .TBot => false
    | .TOnlyMember _ upper
    | .TOnlySelection (.val (.onlyTypeDef upper)) => visit upper
    | .TOnlySelection (.ref _ under) =>
      let index := under.sourceIndex.down
      ((self.captured index).orElse (λ _ => context index)).all (λ typ => noBottom typ context fuel)
    | .TAnd left right
    | .TOr left right => visit left && visit right
    | _ => true

/-- Fuel-bounded subtyping with distributivity and composition through visible member bounds.
A negative result records nonacceptance by this search. -/
def subtype (upper : CompilerTyp) (context : NatBindings CompilerTyp := .empty) : Rec Bool := λ fuel => Id.run do
  -- A comparison to bottom requires a bottom branch in the source or a reachable upper bound.
  if let .TBot := upper.value then
    let rec noBottomBounds (entries : NatBindings CompilerTyp) :=
      match entries with
      | .empty => true
      | .set previous _ entry => noBottom entry context fuel && noBottomBounds previous
    if noBottom self context fuel && noBottomBounds context then return .yield false
  for attempt in [1:fuel + 1] do
    if let .yield accepted := subtypeWith self upper context context attempt then
      return .yield accepted.down
  return .outOfFuel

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
    let boundsOf (typ : CompilerTyp) (context : NatBindings CompilerTyp) (widen : Bool := false) :=
      let inherited (_ : Unit) := typ.memberBounds context context fuel
      if widen then inherited () else
      match typ.memberBounds context .empty fuel with
      | .yield none => inherited ()
      | result => result
    -- Contravariant avoidance collapses an inverted member interval.
    let validate {target} (value : Typ target) (context targetCaptures : NatBindings CompilerTyp) (covariant : Bool) :=
      if avoiding.isNone || covariant then .yield (some value) else
        let typ : CompilerTyp := ⟨target, value, targetCaptures⟩
        (typ.memberBounds context context fuel).flatMap (λ
          | some (lower, upper) =>
            (lower.subtype upper context fuel).map (λ accepted => some (if accepted then value else .TBot))
          | none => .yield (some value))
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
          andThen (boundsOf typ context (avoiding == some index)) (λ (lower, upper) =>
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
            | some typ => andThen (boundsOf typ context) (λ _ =>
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
          let apply (input output : CompilerTyp) :=
            (argType.subtype input bindings.types fuel).flatMap (λ accepted =>
              if !accepted then .yield none else
                isBottom.flatMap (λ isBottom =>
                  if isBottom then .yield (some .TBot) else
                    quoteType (output.instantiate replacement) none bindings.types n id .empty
                      (fuel + 1) (if impure then some output.n else none)))
          (fnType.applyFnType bindings.types bindings.types apply lattice .TBot fuel).map (Option.map result)))

def semType (self : Trm n) (bindings : CompilerBindings) (fuel : Nat) (typ : CompilerTyp) : Prop :=
  self.infer bindings fuel = .yield (some typ)

end AST

end Lp2lc.Active.SysDDiamond
