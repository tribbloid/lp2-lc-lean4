import «Lp2lc».Active.SysDDiamond.Serial.Infra

namespace Lp2lc.Active.SysDDiamond

open Lp2lc.Active.Util

private def withResult {T R : Type 2} (result : Rec.Outcome (Option T)) (absent : R)
    (next : (value : T) → Rec.Outcome R) : Rec.Outcome R :=
  result.flatMap (λ value => value.elim (.yield absent) next)

private def andThen {T R : Type 2} (result : Rec.Outcome (Option T))
    (next : (value : T) → Rec.Outcome (Option R)) : Rec.Outcome (Option R) :=
  withResult result none next

private def lattice {n} (union : Bool) (left right : Typ n) : Typ n :=
  match left, right with
  | .TBot, typ
  | typ, .TBot => if union then typ else .TBot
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

private def exactMember : CompilerTyp :=
  { self with value := .TOnlyMember self.value self.value }

/-- An exact member preserves a reference through substitution. -/
private def memberAlias (index : Nat) : CompilerTyp :=
  let selected : CompilerTyp := ⟨index, .TOnlySelection (.ref IndexEncoding.SerialProxy.only .same), .empty⟩
  selected.exactMember

/-- Each operand keeps its own scope when the two types come from different closures. -/
private def mergeTypes (union : Bool) (left right : CompilerTyp) : CompilerTyp :=
  let source : Parameters := { B := String, I := .Serial, index := ⟨0⟩ }
  ⟨1, lattice union (.TOnlySelection (.ref (P' := source) .only (.lower .same)))
    (.TOnlySelection (.ref IndexEncoding.SerialProxy.only .same)),
    (NatBindings.empty.set 0 left.exactMember).set 1 right.exactMember⟩

private def instantiate (replacement : CompilerTyp) : CompilerTyp :=
  { self with captured := self.captured.set self.n replacement }

/-- A conclusive operand can settle a conjunction or disjunction despite insufficient fuel on the other side. -/
private def combine {T : Type u} [BEq T] (shortCircuit : T)
    (left : Rec.Outcome T) (right : Unit → Rec.Outcome T) : Rec.Outcome T :=
  match left with
  | .yield value => if value == shortCircuit then left else right ()
  | .outOfFuel =>
    match right () with
    | .yield value => if value == shortCircuit then .yield value else .outOfFuel
    | .outOfFuel => .outOfFuel

private abbrev MemberInterval := CompilerTyp × CompilerTyp

private def declaredMember : Option MemberInterval :=
  match self.value with
  | .TOnlyMember lower upper => some ({ self with value := lower }, { self with value := upper })
  | .TBot => some ({ self with value := .TTop }, self)
  | _ => none

private def isBottomInterval (interval : MemberInterval) : Bool :=
  match interval with
  | (⟨_, .TTop, _⟩, ⟨_, .TBot, _⟩) => true
  | _ => false

private def without (entries : NatBindings CompilerTyp) (target : Nat) : NatBindings CompilerTyp :=
  match entries with
  | .empty => .empty
  | .set previous index entry =>
    let previous := without previous target
    if index == target then previous else previous.set index entry

-- Mutual recursion shares the universe of CompilerTyp.
private abbrev Subtyping := ULift.{2} Bool

mutual

/-- Consume the chosen bound while retaining the lexical context for selections. -/
private def viaBounds {T : Type 2} (context bounds : NatBindings CompilerTyp) (empty : T)
    (merge : (first : Rec.Outcome T) → (rest : Unit → Rec.Outcome T) → Rec.Outcome T)
    (use : (lower upper : CompilerTyp) → (remaining : NatBindings CompilerTyp) → Rec.Outcome T)
    (fuel : Nat) (declared : Bool := false) (candidates : NatBindings CompilerTyp := bounds) : Rec.Outcome T :=
  match candidates with
  | .empty => .yield empty
  | .set previous index entry =>
    let remaining := without bounds index
    let typ : CompilerTyp := (context index).getD entry
    let rec emit (lower upper : CompilerTyp) (depth : Nat) : Rec.Outcome T :=
      match depth with
      | 0 => .outOfFuel
      | depth + 1 =>
        match lower.value, upper.value with
        | .TBot, _
        | _, .TTop => .yield empty
        | _, _ =>
          let direct := use lower upper remaining
          if declared then direct else merge direct <| λ _ =>
            -- An interval already ordered by declared bounds contributes no new inverted bounds.
            (lower.subtypeWith upper context .empty .empty depth).flatMap <| λ good =>
              if good.down then .yield empty else
                withResult (lower.memberBounds context remaining depth) empty <| λ (l₁, u₁) =>
                withResult (upper.memberBounds context remaining depth) empty <| λ (l₂, u₂) =>
                (l₁.subtypeWith u₁ context remaining remaining depth).flatMap <| λ consistent =>
                  if !consistent.down then .yield empty else
                    -- Projection tightens a declared member. Other shapes require an inhabitance check.
                    let invert (source target witness : CompilerTyp) :=
                      let inhabits : Rec.Outcome Subtyping := match lower.value with
                        | .TOnlyMember _ _ => .yield ⟨true⟩
                        | _ => witness.exactMember.subtypeWith lower context remaining remaining depth
                      inhabits.flatMap (λ accepted => if accepted.down then emit source target depth else .yield empty)
                    merge (invert u₁ u₂ u₁) (λ _ => invert l₂ l₁ l₁)
    termination_by (depth, 2)
    let available := if declared then .empty else remaining
    let contribution := withResult (typ.memberBounds context available fuel) empty (λ (lower, upper) => emit lower upper fuel)
    merge contribution (λ _ => viaBounds context bounds empty merge use fuel declared previous)
termination_by (fuel, sizeOf candidates + 2)

/-- Project a member interval or a call result through the same lattice and subsumption rules. -/
private def project {T : Type 2} (self : CompilerTyp) (context bounds : NatBindings CompilerTyp)
    (head : (typ : CompilerTyp) → Rec.Outcome (Option T)) (merge : (union : Bool) → (left right : T) → T)
    (members : Bool) (fuel : Nat) : Rec.Outcome (Option T) :=
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    let visit (typ : CompilerTyp) (candidates : NatBindings CompilerTyp := bounds) :=
      typ.project context candidates head merge members fuel
    let intersect := mergeResults false (merge false)
    let direct (_ : Unit) :=
      let branch (value : Typ self.n) := visit { self with value := value }
      match self.value with
      | .TOnlySelection value =>
        withSelection value self.captured context bounds none (λ (_, upper) => visit upper) fuel
      | .TAnd left right => intersect (branch left) (λ _ => branch right)
      | .TOr left right => mergeResults true (merge true) (branch left) (λ _ => branch right)
      | _ => head self
    -- The first inherited interval needs an upper bound with members of its own.
    -- Inversion also needs such an interval before it can expose either endpoint.
    let seed : Rec.Outcome Subtyping := if !members then .yield ⟨true⟩ else
      viaBounds context bounds ⟨false⟩ (combine ⟨true⟩)
        (λ _ upper _ => (visit upper .empty).map (λ result => ⟨result.isSome⟩)) fuel (declared := true)
    seed.flatMap (λ mayInherit => if !mayInherit.down then direct () else
      intersect (direct ()) (λ _ => viaBounds context bounds none intersect (λ lower upper remaining =>
        andThen (visit upper remaining) (λ value =>
          (self.subtypeWith lower context remaining remaining fuel).map (λ accepted =>
            if accepted.down then some value else none))) fuel))
termination_by (fuel, 0)

private def memberBounds (self : CompilerTyp) (context bounds : NatBindings CompilerTyp) :
    RecOpt MemberInterval := λ fuel =>
  let merge (union : Bool) (left right : MemberInterval) :=
    if isBottomInterval left then (if union then right else left)
    else if isBottomInterval right then (if union then left else right)
    else (mergeTypes (!union) left.1 right.1, mergeTypes union left.2 right.2)
  self.project context bounds (λ (typ : CompilerTyp) => .yield typ.declaredMember) merge true fuel
termination_by fuel => (fuel, 1)

/-- Project selections through contextual bounds. Comparisons can first try the declared interval. -/
private def withSelection {n} {T : Type 2} (value : Pure n) (captured context bounds : NatBindings CompilerTyp)
    (absent : T) (use : (interval : MemberInterval) → Rec.Outcome T) (fuel : Nat)
    (alternatives : Option ((first : Rec.Outcome T) → (rest : Unit → Rec.Outcome T) → Rec.Outcome T) := none) :
    Rec.Outcome T :=
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    let read (owner : CompilerTyp) (candidates : NatBindings CompilerTyp) :=
      withResult (owner.memberBounds context candidates fuel) absent use
    let inherit (owner : CompilerTyp) :=
      match bounds, alternatives with
      | .set _ _ _, some merge => merge (read owner .empty) (λ _ => read owner bounds)
      | _, _ => read owner bounds
    match value with
    | .val (.onlyTypeDef typ) =>
      inherit ⟨n, .TOnlyMember typ typ, captured⟩
    | .ref _ under =>
      let index := under.sourceIndex.down
      -- Captured aliases encode substitutions, including the operands of mergeTypes.
      match captured index with
      | some typ => read typ .empty
      | none =>
        match context index with
        | some typ => inherit typ
        | none => .yield absent
    | _ => .yield absent
termination_by (fuel, 0)

/-- Use the same branch acceptance for a call and for comparison against a function type. -/
private def applyFnType {T : Type 2} (self : CompilerTyp) (context bounds : NatBindings CompilerTyp)
    (apply : (input output : CompilerTyp) → Rec.Outcome (Option T))
    (merge : (union : Bool) → (left right : T) → T) (bottom : T) : RecOpt T := λ fuel =>
  let head (typ : CompilerTyp) :=
    match typ.value with
    | .TBot => .yield (some bottom)
    | .TFn input output => apply { typ with value := input } ⟨typ.n + 1, output.apply .only, typ.captured⟩
    | _ => .yield none
  self.project context bounds head merge false fuel
termination_by fuel => (fuel, 1)

/-- Expose a source union or target intersection through nested lattice syntax and selection bounds. -/
private def splitLattice (self : CompilerTyp) (context bounds : NatBindings CompilerTyp) (union : Bool)
    (check : (left right : CompilerTyp) → Rec.Outcome Subtyping) : Rec Subtyping := λ fuel =>
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    let split (headUnion : Bool) (left right : Typ self.n) :=
      let left := { self with value := left }
      let right := { self with value := right }
      if union == headUnion then check left right else
        let distribute (part other : CompilerTyp) :=
          part.splitLattice context bounds union
            (λ first second => check (mergeTypes headUnion first other) (mergeTypes headUnion second other)) fuel
        combine ⟨true⟩ (distribute left right) (λ _ => distribute right left)
    match self.value with
    | .TOr left right => split true left right
    | .TAnd left right => split false left right
    | .TOnlySelection value =>
      withSelection value self.captured context bounds ⟨false⟩ (λ (lower, upper) =>
        (if union then upper else lower).splitLattice context bounds union check fuel) fuel (some (combine ⟨true⟩))
    | _ => .yield ⟨false⟩
termination_by fuel => (fuel, 0)

private def subtypeWith (self upper : CompilerTyp) (context scope bounds : NatBindings CompilerTyp) :
    Rec Subtyping := λ fuel =>
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    -- Structural subgoals can reuse the candidates available when the current composition began.
    let compare (left right : CompilerTyp) (candidates : NatBindings CompilerTyp := bounds) :=
      left.subtypeWith right context scope candidates fuel
    let compareLeft (typ : CompilerTyp) := compare typ upper
    let compareRight (typ : CompilerTyp) := compare self typ
    let both (check : (typ : CompilerTyp) → Rec.Outcome Subtyping) (left right : CompilerTyp) :=
      combine ⟨false⟩ (check left) (λ _ => check right)
    let compareMember (lower upperBound : Typ upper.n) :=
      withResult (self.memberBounds context .empty fuel) ⟨false⟩ (λ (sourceLower, sourceUpper) =>
        combine ⟨false⟩ (compare { upper with value := lower } sourceLower scope)
          (λ _ => compare sourceUpper { upper with value := upperBound } scope))
    let compareFunction (input : Typ upper.n) (output : Binder upper.n .typ) :=
      let input := { upper with value := input }
      let fresh := freshIndex self.n self.captured context upper.scopeIndex
      let alias := memberAlias fresh
      let target : CompilerTyp := ⟨upper.n + 1, output.apply .only, upper.captured⟩
      let apply (domain body : CompilerTyp) :=
        (compare input domain scope).map (λ accepted => if accepted.down then some (body.instantiate alias) else none)
      withResult (self.applyFnType context .empty apply mergeTypes ⟨0, .TBot, .empty⟩ fuel) ⟨false⟩ (λ body =>
        let scope := scope.set fresh input
        body.subtypeWith (target.instantiate alias) (context.set fresh input) scope scope fuel)
    let viaSide (typ : CompilerTyp) (source : Bool) (check : (part : CompilerTyp) → Rec.Outcome Subtyping) :=
      match typ.value, source with
      | .TAnd left right, true
      | .TOr left right, false =>
        combine ⟨true⟩ (check { typ with value := left }) (λ _ =>
          combine ⟨true⟩ (check { typ with value := right }) (λ _ =>
            typ.splitLattice context bounds source (both check) fuel))
      | .TOnlySelection value, _ =>
        withSelection value typ.captured context bounds ⟨false⟩
          (λ (lower, bound) => check (if source then bound else lower)) fuel (some (combine ⟨true⟩))
      | _, _ => .yield ⟨false⟩
    let viaSides (_ : Unit) :=
      combine ⟨true⟩ (viaSide self true compareLeft) (λ _ => viaSide upper false compareRight)
    let direct :=
      match self.value, upper.value with
      | .TBot, _
      | _, .TTop
      | .TLit, .TLit => .yield ⟨true⟩
      | .TOr left right, _ =>
        both compareLeft { self with value := left } { self with value := right }
      | _, .TAnd left right =>
        both compareRight { upper with value := left } { upper with value := right }
      | .TOnlyMember _ _, .TOnlyMember lower bound => compareMember lower bound
      | .TAnd _ _, .TOnlyMember lower bound => combine ⟨true⟩ (compareMember lower bound) viaSides
      | .TFn _ _, .TFn input output => compareFunction input output
      | .TAnd _ _, .TFn input output => combine ⟨true⟩ (compareFunction input output) viaSides
      | .TOnlySelection (.ref _ left), .TOnlySelection (.ref _ right) =>
        let index := left.sourceIndex.down
        if index == right.sourceIndex.down && (self.captured index).isNone &&
            (upper.captured index).isNone && (context index).isSome then .yield ⟨true⟩
        else viaSides ()
      | _, _ => viaSides ()
    -- Retain the source when composing with a bound so lattice branches can use both.
    combine ⟨true⟩ direct (λ _ => viaBounds context bounds ⟨false⟩ (combine ⟨true⟩) (λ lower bound remaining =>
      combine ⟨false⟩ (compare self lower remaining)
        (λ _ => compare (mergeTypes false self bound) upper remaining)) fuel)
termination_by fuel => (fuel, 0)

end

private def noBottomBounds (entries : NatBindings CompilerTyp) (check : (typ : CompilerTyp) → Bool) : Bool :=
  match entries with
  | .empty => true
  | .set previous _ entry => check entry && noBottomBounds previous check

/-- A nested member's lower bound can become an upper bound through inversion. -/
private def noBottom (self : CompilerTyp) (fuel : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    let rec visit {P l} (value : Pre.AST P l) (nested : Bool) : Bool :=
      match value with
      | .TBot => false
      | .TOnlyMember lower upper =>
        (match lower with
        | .TBot => !nested
        | _ => visit lower true) && visit upper true
      | .TOnlySelection (.val (.onlyTypeDef typ)) => visit typ true
      | .TAnd left right
      | .TOr left right => visit left nested && visit right nested
      | _ => true
    visit self.value false && noBottomBounds self.captured (λ (typ : CompilerTyp) => typ.noBottom fuel)

/-- Fuel-bounded subtyping with distributivity and composition through visible member bounds.
A negative result records nonacceptance by this search. -/
def subtype (upper : CompilerTyp) (context : NatBindings CompilerTyp := .empty) : Rec Bool := λ fuel => Id.run do
  -- A comparison to bottom requires a bottom branch in the source or a reachable upper bound.
  if let .TBot := upper.value then
    if self.noBottom fuel && noBottomBounds context (λ (typ : CompilerTyp) => typ.noBottom fuel) then
      return .yield false
  for attempt in [1:fuel + 1] do
    if let .yield accepted := self.subtypeWith upper context context context attempt then
      return .yield accepted.down
    -- Equivalent declared endpoints cannot add an ordering to a lexical comparison.
    if let .set _ _ _ := context then
      if let .yield ⟨false⟩ := self.subtypeWith upper context .empty .empty attempt then
        let equivalent := viaBounds context context ⟨true⟩ (combine ⟨false⟩) (λ lower bound _ =>
          let compare (left right : CompilerTyp) := left.subtypeWith right context .empty .empty attempt
          combine ⟨false⟩ (compare lower bound) (λ _ => compare bound lower)) attempt (declared := true)
        if let .yield ⟨true⟩ := equivalent then
          return .yield false
  return .outOfFuel

end CompilerTyp

namespace AST

/-- Reconstruct a reference only when its source index exists in the target lexical context. -/
private def reference (target index : Nat) : Option (Pure target) :=
  if index == target then some (.ref IndexEncoding.SerialProxy.only .same) else
    match target with
    | 0 => none
    | target + 1 =>
      match reference target index with
      | some (.ref carrier under) => some (.ref carrier (.lower under))
      | _ => none

@[match_pattern] private abbrev bind := @Pre.Binder.mk

/-- Re-express a type in the caller's context. The optional slot identifies an argument subject
to variance-directed avoidance. Following a captured type enters its own scope and clears that slot. -/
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
    -- Contravariant avoidance collapses an inverted member interval.
    let validate {target} (value : Typ target) (context targetCaptures : NatBindings CompilerTyp) (covariant : Bool) :=
      if avoiding.isNone || covariant then .yield (some value) else
        let typ : CompilerTyp := ⟨target, value, targetCaptures⟩
        withResult (typ.memberBounds context context fuel) (some value) (λ (lower, upper) =>
          (lower.subtype upper context fuel).map (λ accepted => some (if accepted then value else .TBot)))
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
        | some (typ : CompilerTyp) =>
          let avoid := avoiding == some index
          let quoteBounds (interval : CompilerTyp.MemberInterval) :=
            let (lower, upper) := interval
            if avoid then
              follow (if covariant then upper else lower) none context target names targetCaptures
            else
              let exact := CompilerTyp.combine false (lower.subtype upper context fuel)
                (λ _ => upper.subtype lower context fuel)
              exact.flatMap (λ accepted =>
                if accepted then follow upper none context target names targetCaptures else .yield none)
          -- Exact captures stand for substituted types, including the operands of mergeTypes.
          match if avoid then none else typ.declaredMember with
          | some interval => quoteBounds interval
          | none => andThen (typ.memberBounds context context fuel) quoteBounds
        | none =>
          match imports with
          | some bindings =>
            match bindings index with
            | some value => follow ⟨value.n, .TOnlySelection (.val value.value), .empty⟩ (some value.captured)
                context target names targetCaptures
            | none => .yield none
          | none =>
            match context index with
            | some typ =>
              let selected := .yield ((reference target (names index)).map .TOnlySelection)
              if typ.declaredMember.isSome then selected
              else andThen (typ.memberBounds context context fuel) (λ _ => selected)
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
          let alias :=
            match arg with
            | .pure (.ref _ under) =>
              let index := under.sourceIndex.down
              (bindings.types index).map (λ _ => CompilerTyp.memberAlias index)
            | _ => none
          let apply (input output : CompilerTyp) :=
            (argType.subtype input bindings.types fuel).flatMap (λ accepted =>
              if !accepted then .yield none else
                isBottom.flatMap (λ isBottom =>
                  if isBottom then .yield (some .TBot) else
                    quoteType (output.instantiate (alias.getD argType)) none bindings.types n id .empty
                      (fuel + 1) (if alias.isNone then some output.n else none)))
          (fnType.applyFnType bindings.types bindings.types apply lattice .TBot fuel).map (Option.map result)))

def semType (self : Trm n) (bindings : CompilerBindings) (fuel : Nat) (typ : CompilerTyp) : Prop :=
  self.infer bindings fuel = .yield (some typ)

end AST

end Lp2lc.Active.SysDDiamond
