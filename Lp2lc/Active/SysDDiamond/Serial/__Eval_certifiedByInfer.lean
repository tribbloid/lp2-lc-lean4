import Batteries.Tactic.OpenPrivate

import «Lp2lc».Active.SysDDiamond.Serial.Infer

namespace Lp2lc.Active.SysDDiamond.AST

open Lp2lc.Active.Util

open private withResult andThen lattice mergeResults
  CompilerTyp.scopeIndex CompilerTyp.freshIndex CompilerTyp.memberAlias CompilerTyp.instantiate CompilerTyp.combine
  CompilerTyp.isBottomInterval CompilerTyp.declaredMember CompilerTyp.mergeTypes CompilerTyp.without
  CompilerTyp.exactMember CompilerTyp.Subtyping CompilerTyp.MemberInterval
  CompilerTyp.viaBounds CompilerTyp.viaBounds.emit CompilerTyp.project CompilerTyp.memberBounds
  CompilerTyp.withSelection CompilerTyp.applyFnType CompilerTyp.splitLattice CompilerTyp.subtypeWith
  CompilerTyp.noBottomBounds CompilerTyp.noBottom CompilerTyp.noBottom.visit
  quoteType quoteType.visit resolveType
  from Lp2lc.Active.SysDDiamond.Serial.Infer

namespace CertifiedByInfer

/-- Each captured binding is an exact member whose own captures obey the same restriction. -/
inductive ExactCapturesBindings : (bindings : NatBindings CompilerTyp) → Prop where
  | empty : ExactCapturesBindings .empty
  | set {bindings index n captured typ}
      (previous : ExactCapturesBindings bindings) (entry : ExactCapturesBindings captured) :
      ExactCapturesBindings (bindings.set index ⟨n, .TOnlyMember typ typ, captured⟩)

def exactCaptures (typ : CompilerTyp) : Prop := ExactCapturesBindings typ.captured

variable {n}

private def uncaptured (typ : Typ n) : CompilerTyp := ⟨n, typ, .empty⟩

private abbrev SerialParams (n : Nat) : Parameters := { B := String, I := .Serial, index := ⟨n⟩ }

/-- Each operand keeps its lexical runtime when types from different scopes are combined. -/
inductive SemTyp : Type 2 where
  | closure (runtime : ExeBindings) (typ : CompilerTyp)
  | meet (left right : SemTyp)
  | join (left right : SemTyp)

/-- The pure expression and its lexical bindings used to interpret a selection. -/
structure PureClosure where
  runtime : ExeBindings
  n : Nat
  value : Pure n
  captured : NatBindings CompilerTyp

private def selection (pure : PureClosure) : SemTyp :=
  .closure pure.runtime ⟨pure.n, .TOnlySelection pure.value, pure.captured⟩

structure FunctionType where
  runtime : ExeBindings
  input : CompilerTyp
  output : Binder input.n .typ

namespace FunctionType
variable (self : FunctionType)

def asType : SemTyp :=
  .closure self.runtime { self.input with value := .TFn self.input.value self.output }

def inputType : SemTyp := .closure self.runtime self.input

def openOutput (slot : Nat) (runtime : ExeBindings := self.runtime) : SemTyp :=
  .closure runtime (CompilerTyp.instantiate
    ⟨self.input.n + 1, self.output.apply .only, self.input.captured⟩ (CompilerTyp.memberAlias slot))

end FunctionType

structure MemberType where
  runtime : ExeBindings
  lower : CompilerTyp
  upper : Typ lower.n

namespace MemberType
variable (self : MemberType)

def asType : SemTyp :=
  .closure self.runtime { self.lower with value := .TOnlyMember self.lower.value self.upper }

def lowerType : SemTyp := .closure self.runtime self.lower

def upperType : SemTyp := .closure self.runtime { self.lower with value := self.upper }

end MemberType

mutual

inductive Sub : (context : NatBindings SemTyp) → (left right : SemTyp) → Prop where
  | sub_bot {context runtime n captured} (right : SemTyp) : Sub context (.closure runtime ⟨n, .TBot, captured⟩) right
  | sub_top {context runtime n captured} (left : SemTyp) : Sub context left (.closure runtime ⟨n, .TTop, captured⟩)
  | sub_lit {context runtime runtime' n m captured captured'} :
      Sub context (.closure runtime ⟨n, .TLit, captured⟩) (.closure runtime' ⟨m, .TLit, captured'⟩)
  | sub_and11 {context first second right} (sub : Sub context first right) :
      Sub context (.meet first second) right
  | sub_and12 {context first second right} (sub : Sub context second right) :
      Sub context (.meet first second) right
  | sub_and2 {context left first second} (toFirst : Sub context left first) (toSecond : Sub context left second) :
      Sub context left (.meet first second)
  | sub_or21 {context left first second} (sub : Sub context left first) :
      Sub context left (.join first second)
  | sub_or22 {context left first second} (sub : Sub context left second) :
      Sub context left (.join first second)
  | sub_or1 {context first second right} (fromFirst : Sub context first right) (fromSecond : Sub context second right) :
      Sub context (.join first second) right
  | sub_and_open {context runtime n first second captured} :
      Sub context (.closure runtime ⟨n, .TAnd first second, captured⟩)
        (.meet (.closure runtime ⟨n, first, captured⟩) (.closure runtime ⟨n, second, captured⟩))
  | sub_and_close {context runtime n first second captured} :
      Sub context (.meet (.closure runtime ⟨n, first, captured⟩) (.closure runtime ⟨n, second, captured⟩))
        (.closure runtime ⟨n, .TAnd first second, captured⟩)
  | sub_or_open {context runtime n first second captured} :
      Sub context (.closure runtime ⟨n, .TOr first second, captured⟩)
        (.join (.closure runtime ⟨n, first, captured⟩) (.closure runtime ⟨n, second, captured⟩))
  | sub_or_close {context runtime n first second captured} :
      Sub context (.join (.closure runtime ⟨n, first, captured⟩) (.closure runtime ⟨n, second, captured⟩))
        (.closure runtime ⟨n, .TOr first second, captured⟩)
  | sub_or_elim {context} (left first second : SemTyp) :
      Sub context (.meet left (.join first second)) (.join (.meet left first) (.meet left second))
  | sub_refl_sel {context runtime runtime' n m leftIndex rightIndex captured captured'}
      {source source' : Parameters} {carrier carrier'}
      {under : source.Under (SerialParams n)} {under' : source'.Under (SerialParams m)}
      (leftSlot : under.sourceIndex.down = leftIndex) (rightSlot : under'.sourceIndex.down = rightIndex)
      (leftOpen : captured leftIndex = none) (rightOpen : captured' rightIndex = none)
      (bound : SameBinding context leftIndex rightIndex runtime runtime') :
      Sub context (selection ⟨runtime, n, .ref carrier under, captured⟩)
        (selection ⟨runtime', m, .ref carrier' under', captured'⟩)
  | sub_sel1 {context pure} {member : MemberType} (has : Has context pure member.asType) :
      Sub context (selection pure) member.upperType
  | sub_sel2 {context pure} {member : MemberType} (has : Has context pure member.asType) :
      Sub context member.lowerType (selection pure)
  | sub_mem {context} {left right : MemberType}
      (lower : Sub context right.lowerType left.lowerType) (upper : Sub context left.upperType right.upperType) :
      Sub context left.asType right.asType
  | sub_mem_meet {context left right} {first second target : MemberType}
      (firstMember : Sub context left first.asType) (secondMember : Sub context right second.asType)
      (lower : Sub context target.lowerType (.join first.lowerType second.lowerType))
      (upper : Sub context (.meet first.upperType second.upperType) target.upperType) :
      Sub context (.meet left right) target.asType
  | sub_all {context} {left right : FunctionType} (excluded : List Nat)
      (input : Sub context right.inputType left.inputType)
      (output : ∀ (fresh : Nat) (_available : fresh ∉ excluded)
        (_leftFresh : left.runtime fresh = none) (_rightFresh : right.runtime fresh = none),
        Sub (context.set fresh right.inputType) (left.openOutput fresh) (right.openOutput fresh)) :
      Sub context left.asType right.asType
  /-- Restrict both functions to the same target domain before intersecting their outputs. -/
  | sub_fn_meet {context} {left right target : FunctionType} (excluded : List Nat)
      (leftAccepts : Sub context target.inputType left.inputType) (rightAccepts : Sub context target.inputType right.inputType)
      (output : ∀ (fresh : Nat) (_available : fresh ∉ excluded)
        (_leftFresh : left.runtime fresh = none) (_rightFresh : right.runtime fresh = none)
        (_targetFresh : target.runtime fresh = none),
        Sub (context.set fresh target.inputType)
          (.meet (left.openOutput fresh) (right.openOutput fresh)) (target.openOutput fresh)) :
      Sub context (.meet left.asType right.asType) target.asType
  | sub_trans {context left middle right} (first : Sub context left middle) (second : Sub context middle right) :
      Sub context left right

inductive SameBinding : (context : NatBindings SemTyp) → (leftIndex rightIndex : Nat) →
    (left right : ExeBindings) → Prop where
  | hypothetical {context index left right typ}
      (leftUnbound : left index = none) (rightUnbound : right index = none) (bound : context index = some typ) :
      SameBinding context index index left right
  | runtime {context leftIndex rightIndex left right value typ}
      (leftFound : left leftIndex = some value) (rightFound : right rightIndex = some value)
      (typed : HasType value.captured .empty value.value.asTrm typ) :
      SameBinding context leftIndex rightIndex left right

inductive Has : (context : NatBindings SemTyp) → (pure : PureClosure) → (typ : SemTyp) → Prop where
  | has_mem {context runtime n captured} (typ : Typ n) :
      Has context ⟨runtime, n, .val (.onlyTypeDef typ), captured⟩ (.closure runtime ⟨n, .TOnlyMember typ typ, captured⟩)
  | has_var {context runtime n captured index typ} {source : Parameters} {carrier}
      {under : source.Under (SerialParams n)}
      (slot : under.sourceIndex.down = index) (unshadowed : captured index = none)
      (noRuntime : runtime index = none) (found : context index = some typ) :
      Has context ⟨runtime, n, .ref carrier under, captured⟩ typ
  | has_cap {context runtime n m captured captured' index} {source : Parameters} {carrier}
      {under : source.Under (SerialParams n)} {typ}
      (slot : under.sourceIndex.down = index) (exact : ExactCapturesBindings captured')
      (found : captured index = some ⟨m, .TOnlyMember typ typ, captured'⟩) :
      Has context ⟨runtime, n, .ref carrier under, captured⟩ (.closure runtime ⟨m, .TOnlyMember typ typ, captured'⟩)
  | has_runtime {context runtime n captured index value typ} {source : Parameters} {carrier}
      {under : source.Under (SerialParams n)}
      (slot : under.sourceIndex.down = index) (unshadowed : captured index = none)
      (found : runtime index = some value) (typed : HasType value.captured .empty value.value.asTrm typ) :
      Has context ⟨runtime, n, .ref carrier under, captured⟩ typ
  | has_sub {context pure left right} (has : Has context pure left) (sub : Sub context left right) :
      Has context pure right

inductive Calls : (runtime : ExeBindings) → (context : NatBindings SemTyp) → {n : Nat} → (arg : Trm n) →
    (argType callee result : SemTyp) → Prop where
  | arrow_ref {runtime context n argType entry} {source : Parameters} {carrier} {under : source.Under (SerialParams n)}
      {callee : FunctionType} (accepts : Sub context argType callee.inputType)
      (noRuntime : runtime under.sourceIndex.down = none) (calleeNoRuntime : callee.runtime under.sourceIndex.down = none)
      (found : context under.sourceIndex.down = some entry) :
      Calls runtime context (.pure (.ref carrier under)) argType callee.asType
        (callee.openOutput under.sourceIndex.down)
  | arrow_runtime {runtime context n argType value} {source : Parameters} {carrier}
      {under : source.Under (SerialParams n)} {callee : FunctionType} (slot : Nat)
      (accepts : Sub context argType callee.inputType)
      (found : runtime under.sourceIndex.down = some value)
      (valueTyped : HasType value.captured .empty value.value.asTrm argType)
      (calleeFresh : callee.runtime slot = some value ∨
        (callee.runtime slot = none ∧ CompilerTyp.scopeIndex callee.input + 1 < slot)) :
      Calls runtime context (.pure (.ref carrier under)) argType callee.asType
        (callee.openOutput slot (callee.runtime.set slot value))
  | arrow {runtime context n} {arg : Trm n} {argType} {callee : FunctionType} {result}
      (accepts : Sub context argType callee.inputType) (excluded : List Nat)
      (output : ∀ (fresh : Nat) (_available : fresh ∉ excluded) (_calleeFresh : callee.runtime fresh = none),
        Sub (context.set fresh argType) (callee.openOutput fresh) result) :
      Calls runtime context arg argType callee.asType result
  | bottom {runtime context n} {arg : Trm n} {argType calleeRuntime m captured} :
      Calls runtime context arg argType (.closure calleeRuntime ⟨m, .TBot, captured⟩)
        (.closure runtime (uncaptured (.TBot : Typ n)))
  | narrow {runtime context n} {arg : Trm n} {argType callee accepted result}
      (sub : Sub context callee accepted) (call : Calls runtime context arg argType accepted result) :
      Calls runtime context arg argType callee result
  | meet {runtime context n} {arg : Trm n} {argType callee first second}
      (left : Calls runtime context arg argType callee first) (right : Calls runtime context arg argType callee second) :
      Calls runtime context arg argType callee (.meet first second)
  | join {runtime context n} {arg : Trm n} {argType left right first second}
      (leftCall : Calls runtime context arg argType left first) (rightCall : Calls runtime context arg argType right second) :
      Calls runtime context arg argType (.join left right) (.join first second)

inductive HasType : (runtime : ExeBindings) → (context : NatBindings SemTyp) → {n : Nat} → (term : Trm n) →
    (typ : SemTyp) → Prop where
  | typing_lit {runtime context n} (repr : String) :
      HasType runtime context (Val.asTrm (.lit repr : Val n)) (.closure runtime (uncaptured (.TLit : Typ n)))
  | typing_mem {runtime context n} (typ : Typ n) :
      HasType runtime context (Val.asTrm (.onlyTypeDef typ)) (.closure runtime (uncaptured (.TOnlyMember typ typ)))
  | typing_fn {runtime context n input body} {output : Binder n .typ}
      (bodyTyped : HasType (runtime.without (n + 1))
        (context.set (n + 1) (.closure runtime (uncaptured input)))
        (body.apply .only) (.closure (runtime.without (n + 1)) (uncaptured (output.apply .only)))) :
      HasType runtime context (Val.asTrm (.fn input body)) (.closure runtime (uncaptured (.TFn input output)))
  | typing_primitive {runtime context n} (output : Binder n .typ) (op : (repr : String) → Val n) :
      HasType runtime context (Val.asTrm (.fnPrimitive output op)) (.closure runtime (uncaptured (.TFn .TLit output)))
  | typing_var {runtime context n typ} {source : Parameters} {carrier} {under : source.Under (SerialParams n)}
      (noRuntime : runtime under.sourceIndex.down = none) (found : context under.sourceIndex.down = some typ) :
      HasType runtime context (.pure (.ref carrier under)) typ
  | typing_runtime {runtime context n value typ} {source : Parameters} {carrier} {under : source.Under (SerialParams n)}
      (found : runtime under.sourceIndex.down = some value)
      (typed : HasType value.captured .empty value.value.asTrm typ) :
      HasType runtime context (.pure (.ref carrier under)) typ
  | typing_app {runtime context n} {fn arg : Trm n} {callee argType result}
      (fnTyped : HasType runtime context fn callee) (argTyped : HasType runtime context arg argType)
      (call : Calls runtime context arg argType callee result) : HasType runtime context (.apply fn arg) result
  | typing_app_bot {runtime context n} {fn arg : Trm n} {callee}
      (fnTyped : HasType runtime context fn callee)
      (argTyped : HasType runtime context arg (.closure runtime (uncaptured (.TBot : Typ n)))) :
      HasType runtime context (.apply fn arg) (.closure runtime (uncaptured (.TBot : Typ n)))
  | typing_and {runtime context n} {term : Trm n} {first second}
      (left : HasType runtime context term first) (right : HasType runtime context term second) :
      HasType runtime context term (.meet first second)
  | typing_sub {runtime context n} {term : Trm n} {left right}
      (typed : HasType runtime context term left) (sub : Sub context left right) : HasType runtime context term right

end

abbrev CertifiedVal (typ : CompilerTyp) :=
  { value : ExeVal // HasType value.captured .empty value.value.asTrm (.closure .empty typ) }

abbrev Result (typ : CompilerTyp) := Rec (Return (CertifiedVal typ))

private def liftContext (context : NatBindings CompilerTyp) : NatBindings SemTyp :=
  match context with
  | .empty => .empty
  | .set previous index entry => (liftContext previous).set index (.closure .empty entry)

variable {m fuel typ rt capT} {cap : ExeBindings} {val : Val n}

theorem subtypeSound {left right context}
    (leftExact : exactCaptures left) (rightExact : exactCaptures right)
    (contextExact : ∀ (index : Nat) (entry : CompilerTyp) (_found : context index = some entry), exactCaptures entry)
    (accepted : left.subtype right context fuel = .yield true) :
    Sub (liftContext context) (.closure .empty left) (.closure .empty right) := sorry

/-- Inference using runtime imports starts with an empty hypothetical context. -/
theorem inferSound {self : Trm n} (inferred : self.infer cap fuel = .yield (some typ)) :
    HasType cap .empty self (.closure .empty typ) := sorry

/-- Literals, functions, and type members are the value shapes observed by canonical forms. -/
private inductive Shape (Member : Type 1) : Type 1 where
  | literal
  | function
  | member (body : Member)

/-- Depth zero observes the member tag. Each successor also observes the alias at the preceding depth. -/
private def MemberObservation (depth : Nat) : Type 1 :=
  match depth with
  | 0 => PUnit
  | depth + 1 => (shape : Shape (MemberObservation depth)) → Prop

/-- The observable part of a value shape at a fixed depth. -/
private abbrev Observation (depth : Nat) := Shape (MemberObservation depth)

/-- A type's interpretation at every observation depth. -/
private abbrev Denotation := (depth : Nat) → (shape : Observation depth) → Prop

/-- Lookup of a denoted value by lexical slot. -/
private abbrev ShapeEnv := (index : Nat) → Shape Denotation

/-- Reduce a value's alias to the observation depth. -/
private def observe (value : Shape Denotation) (depth : Nat) : Observation depth :=
  match value with
  | .literal => .literal
  | .function => .function
  | .member body =>
    .member (match depth with
      | 0 => PUnit.unit
      | depth + 1 => body depth)

/-- Inclusion of two predicates at the same depth. -/
private def observationSubset {depth} (left right : (shape : Observation depth) → Prop) : Prop :=
  ∀ (shape : Observation depth) (_accepted : left shape), right shape

/-- Subtyping preserves every observation. -/
private def denotationSubset (left right : Denotation) : Prop :=
  ∀ (depth : Nat), observationSubset (left depth) (right depth)

/-- Membership of a value requires all its observations to belong to the type. -/
private def satisfies (value : Shape Denotation) (typ : Denotation) : Prop :=
  ∀ (depth : Nat), typ depth (observe value depth)

/-- Lift a logical connective to combine two denotations pointwise. -/
private def combineDenotation (combine : (left right : Prop) → Prop) (left right : Denotation)
    (depth : Nat) (shape : Observation depth) : Prop :=
  combine (left depth shape) (right depth shape)

/-- A member alias lies between the bounds at each depth where its contents can be observed. -/
private def memberDenotation (lower upper : Denotation) (depth : Nat)
    (shape : Observation depth) : Prop :=
  match shape with
  | .member body =>
    match depth with
    | 0 => True
    | depth + 1 => observationSubset (lower depth) body ∧ observationSubset body (upper depth)
  | _ => False

/-- A selection denotes the owner's exact alias. -/
private def selectedDenotation (owner : Shape Denotation) (depth : Nat)
    (shape : Observation depth) : Prop :=
  match owner with
  | .member body => body depth shape
  | _ => False

/-- The semantic result for each syntactic category. Computations carry no shape. -/
private abbrev SyntaxMeaning (label : Label) : Type 1 :=
  match label with
  | .typ => Denotation
  | .trm => PUnit
  | _ => Shape Denotation

/-- Interpret type syntax and its pure owners using the same lexical scope. -/
private def syntaxMeaning {parameters label}
    (scope : (index : parameters.I.Index) → Shape Denotation) (term : Pre.AST parameters label) :
    SyntaxMeaning label :=
  match term with
  | .TBot => λ _depth _shape => False
  | .TTop => λ _depth _shape => True
  | .TLit => λ _depth shape => shape = .literal
  | .TFn _ _ => λ _depth shape => shape = .function
  | .TAnd left right => combineDenotation And (syntaxMeaning scope left) (syntaxMeaning scope right)
  | .TOr left right => combineDenotation Or (syntaxMeaning scope left) (syntaxMeaning scope right)
  | .TOnlyMember lower upper => memberDenotation (syntaxMeaning scope lower) (syntaxMeaning scope upper)
  | .TOnlySelection owner => selectedDenotation (syntaxMeaning scope owner)
  | .val value => syntaxMeaning (label := .val) scope value
  | .ref _ under => scope under.sourceIndex
  | .lit _ => .literal
  | .fn _ _ => .function
  | .fnPrimitive _ _ => .function
  | .onlyTypeDef body => .member (syntaxMeaning scope body)
  | .pure _ => PUnit.unit
  | .apply _ _ => PUnit.unit
termination_by structural term

/-- Adapt the serial source index to the finite maps' natural-number keys. -/
private def serialMeaning {label} (scope : ShapeEnv) (term : SysDDiamond.AST n label) : SyntaxMeaning label :=
  syntaxMeaning (λ index => scope (ULift.down index)) term

/-- Interpret each closure with its own captures, using the fallback for absent slots. -/
private noncomputable def bindingShapes {Tree}
    (bindings : NatBindings (Closure Tree))
    (entryShape : ∀ {index} (_value : Tree index) (_scope : ShapeEnv), Shape Denotation)
    (fallback : ShapeEnv) (index : Nat) : Shape Denotation :=
  Closure.rec_1
    (motive_1 := λ _entry => Shape Denotation)
    (motive_2 := λ _entries => ShapeEnv)
    (λ _index value _captured scope => entryShape value scope)
    fallback
    (λ _previous key _entry prior value slot => if key = slot then value else prior slot)
    bindings index

/-- Looking up a denoted binding interprets exactly the closure found by the original map. -/
private theorem bindingShapesLookup {Tree entryShape fallback}
    (bindings : NatBindings (Closure Tree)) (index : Nat) :
    bindingShapes bindings entryShape fallback index =
      (bindings index).elim (fallback index)
        (λ entry => entryShape entry.value (bindingShapes entry.captured entryShape fallback)) := by
  induction bindings with
  | empty => rfl
  | set previous key entry ih =>
    cases entry with
    | mk depth value captured =>
      change (if key = index then entryShape value (bindingShapes captured entryShape fallback)
        else bindingShapes previous entryShape fallback index) = _
      by_cases found : key = index
      · simp [NatBindings.get, found]
      · simpa [NatBindings.get, found] using ih

/-- Runtime bindings use their own captured scopes. An absent slot has no selectable member. -/
private noncomputable def runtimeShapes (runtime : ExeBindings) (index : Nat) : Shape Denotation :=
  bindingShapes runtime (λ value scope => serialMeaning scope value) (λ _index => .literal) index

/-- Compiler captures shadow runtime slots and keep the runtime available inside aliases.
A captured member exposes its upper bound, which is its exact alias in `Has.has_cap`. -/
private noncomputable def closureShapes (runtime : ExeBindings) (captured : NatBindings CompilerTyp) (index : Nat) :
    Shape Denotation :=
  bindingShapes captured
    (λ value scope =>
      match value with
      | .TOnlyMember _ body => .member (serialMeaning scope body)
      | _ => .literal)
    (runtimeShapes runtime) index

/-- Interpret each semantic type using its own runtime and compiler captures. -/
private noncomputable def semDenotation (ty : SemTyp) : Denotation :=
  match ty with
  | .closure runtime compiled => serialMeaning (closureShapes runtime compiled.captured) compiled.value
  | .meet left right => combineDenotation And (semDenotation left) (semDenotation right)
  | .join left right => combineDenotation Or (semDenotation left) (semDenotation right)

/-- An exact alias inhabits a member with the same lower and upper bounds. -/
private theorem exactMemberDenotes (body : Denotation) : satisfies (.member body) (memberDenotation body body) := by
  intro depth
  cases depth with
  | zero => trivial
  | succ depth =>
    constructor <;> intro _shape accepted <;> exact accepted

/-- Observing the owner one level deeper bounds its selected type at the requested depth. -/
private theorem selectedBounds {owner lower upper} (accepted : satisfies owner (memberDenotation lower upper))
    (depth : Nat) :
    observationSubset (lower depth) (selectedDenotation owner depth) ∧
      observationSubset (selectedDenotation owner depth) (upper depth) := by
  cases owner with
  | member _body => exact accepted (depth + 1)
  | _ => exact False.elim (accepted 0)

/-- An unshadowed compiler slot takes its value from the runtime. -/
private theorem unshadowedShape {index} (unshadowed : capT index = none) :
    closureShapes rt capT index = runtimeShapes rt index := by
  rw [closureShapes, bindingShapesLookup, unshadowed]
  rfl

/-- A runtime slot denotes the stored value in the stored closure's own lexical scope. -/
private theorem runtimeShapeFound {index value} (found : cap index = some value) :
    runtimeShapes cap index = serialMeaning (runtimeShapes value.captured) value.value := by
  rw [runtimeShapes, bindingShapesLookup, found]
  rfl

/-- Closed value typing preserves observations. The mutual induction uses function shape
without inspecting function bodies or dependent result types. -/
private theorem valueDenotes (typed : HasType cap .empty val.asTrm typ) :
    satisfies (serialMeaning (runtimeShapes cap) val) (semDenotation typ) := by
  apply HasType.rec
    (motive_1 := λ context left right _sub =>
      ∀ (_closed : context = .empty), denotationSubset (semDenotation left) (semDenotation right))
    (motive_2 := λ context leftIndex rightIndex left right _binding =>
      ∀ (_closed : context = .empty), runtimeShapes left leftIndex = runtimeShapes right rightIndex)
    (motive_3 := λ context pure ty _has =>
      ∀ (_closed : context = .empty),
        satisfies (serialMeaning (closureShapes pure.runtime pure.captured) pure.value) (semDenotation ty))
    (motive_4 := λ _runtime _context {_index} _arg _argType _callee _result _call => True)
    (motive_5 := λ runtime context {index} term ty _typed =>
      ∀ (_closed : context = .empty) (value : Val index) (_isValue : term = value.asTrm),
        satisfies (serialMeaning (runtimeShapes runtime) value) (semDenotation ty))
    (t := typed)
  case sub_and11 =>
    intro _context _first _second _right _sub ih closed depth shape accepted
    exact ih closed depth shape accepted.1
  case sub_and12 =>
    intro _context _first _second _right _sub ih closed depth shape accepted
    exact ih closed depth shape accepted.2
  case sub_and2 =>
    intro _context _left _first _second _toFirst _toSecond firstIH secondIH closed depth shape accepted
    exact ⟨firstIH closed depth shape accepted, secondIH closed depth shape accepted⟩
  case sub_or21 =>
    intro _context _left _first _second _sub ih closed depth shape accepted
    exact Or.inl (ih closed depth shape accepted)
  case sub_or22 =>
    intro _context _left _first _second _sub ih closed depth shape accepted
    exact Or.inr (ih closed depth shape accepted)
  case sub_or1 =>
    intro _context _first _second _right _fromFirst _fromSecond firstIH secondIH closed depth shape accepted
    exact accepted.elim (firstIH closed depth shape) (secondIH closed depth shape)
  case sub_or_elim =>
    intro _context _left _first _second _closed _depth _shape accepted
    exact accepted.2.elim (λ first => Or.inl ⟨accepted.1, first⟩) (λ second => Or.inr ⟨accepted.1, second⟩)
  case sub_refl_sel =>
    intro _context leftRuntime rightRuntime _leftN _rightN _leftIndex _rightIndex leftCaptured rightCaptured
      _leftSource _rightSource _leftCarrier _rightCarrier leftUnder rightUnder leftSlot rightSlot
      leftOpen rightOpen _bound same closed
    change denotationSubset
      (selectedDenotation (closureShapes leftRuntime leftCaptured leftUnder.sourceIndex.down))
      (selectedDenotation (closureShapes rightRuntime rightCaptured rightUnder.sourceIndex.down))
    rw [leftSlot, rightSlot, unshadowedShape leftOpen, unshadowedShape rightOpen, same closed]
    intro _depth _shape accepted
    exact accepted
  case sub_sel1 =>
    intro _context _pure _member _has ih closed depth
    exact (selectedBounds (ih closed) depth).2
  case sub_sel2 =>
    intro _context _pure _member _has ih closed depth
    exact (selectedBounds (ih closed) depth).1
  case sub_mem =>
    intro _context _left _right _lower _upper lowerIH upperIH closed depth shape accepted
    cases shape <;> try exact accepted
    cases depth with
    | zero => trivial
    | succ depth =>
      exact ⟨λ point allowed => accepted.1 point (lowerIH closed depth point allowed),
        λ point allowed => upperIH closed depth point (accepted.2 point allowed)⟩
  case sub_mem_meet =>
    intro _context _left _right _first _second _target _firstMember _secondMember _lower _upper
      firstIH secondIH lowerIH upperIH closed depth shape accepted
    have firstFits := firstIH closed depth shape accepted.1
    have secondFits := secondIH closed depth shape accepted.2
    cases shape <;> try exact firstFits
    cases depth with
    | zero => trivial
    | succ depth =>
      constructor
      · intro point allowed
        cases lowerIH closed depth point allowed with
        | inl left => exact firstFits.1 point left
        | inr right => exact secondFits.1 point right
      · intro point allowed
        exact upperIH closed depth point ⟨firstFits.2 point allowed, secondFits.2 point allowed⟩
  case sub_fn_meet =>
    intro _context _left _right _target _excluded _leftAccepts _rightAccepts _output _leftIH _rightIH _outputIH
      _closed _depth _shape accepted
    exact accepted.1
  case sub_trans =>
    intro _context _left _middle _right _first _second firstIH secondIH closed depth shape accepted
    exact secondIH closed depth shape (firstIH closed depth shape accepted)
  case hypothetical | has_var =>
    intros
    rename_i found closed
    cases closed
    cases found
  case runtime =>
    intro _context _leftIndex _rightIndex _left _right _value _typ leftFound rightFound _typed _ih _closed
    exact (runtimeShapeFound leftFound).trans (runtimeShapeFound rightFound).symm
  case has_mem =>
    intro _context _runtime _index _captured _body _closed
    exact exactMemberDenotes _
  case has_cap =>
    intro _context runtime _n _m captured _captured' _index _source _carrier under _typ slot _exact found _closed
    change satisfies (closureShapes runtime captured under.sourceIndex.down) _
    rw [slot, closureShapes, bindingShapesLookup, found]
    exact exactMemberDenotes _
  case has_runtime =>
    intro _context runtime _n captured _index value _typ _source _carrier under slot unshadowed found _typed ih _closed
    change satisfies (closureShapes runtime captured under.sourceIndex.down) _
    rw [slot, unshadowedShape unshadowed, runtimeShapeFound found]
    exact ih rfl value.value rfl
  case has_sub =>
    intro _context _pure _left _right _has _sub hasIH subIH closed depth
    exact subIH closed depth _ (hasIH closed depth)
  case typing_and =>
    intro _runtime _context _index _term _first _second _left _right firstIH secondIH closed value isValue depth
    exact ⟨firstIH closed value isValue depth, secondIH closed value isValue depth⟩
  case typing_sub =>
    intro _runtime _context _index _term _left _right _typed _sub typedIH subIH closed value isValue depth
    exact subIH closed depth _ (typedIH closed value isValue depth)
  -- The remaining cases reduce to lattice bounds, identities, or the constructors of a value.
  all_goals first
  | rfl
  | repeat intro
    first
    | exact True.intro
    | assumption
    | contradiction
  | intros
    rename_i isValue
    cases Pre.AST.pure.inj isValue <;> first
    | exact exactMemberDenotes _
    | intro _depth
      rfl

theorem notBottom : ¬ HasType cap .empty val.asTrm (.closure rt ⟨m, .TBot, capT⟩) := by
  intro typed
  exact valueDenotes typed 0

theorem canonicalLit (typed : HasType cap .empty val.asTrm (.closure rt ⟨m, .TLit, capT⟩)) :
    ∃ repr, val = .lit repr := by
  have shape := valueDenotes typed 0
  cases val with
  | lit repr => exact ⟨repr, rfl⟩
  | _ => cases shape

theorem canonicalMember {lower upper}
    (typed : HasType cap .empty val.asTrm (.closure rt ⟨m, .TOnlyMember lower upper, capT⟩)) :
    ∃ body, val = .onlyTypeDef body := by
  have shape := valueDenotes typed 0
  cases val with
  | onlyTypeDef body => exact ⟨body, rfl⟩
  | _ => cases shape

theorem canonicalFn {input output}
    (typed : HasType cap .empty val.asTrm (.closure rt ⟨m, .TFn input output, capT⟩)) :
    (∃ input' body, val = .fn input' body) ∨ (∃ output' op, val = .fnPrimitive output' op) := by
  have shape := valueDenotes typed 0
  cases val with
  | fn input' body => exact Or.inl ⟨input', body, rfl⟩
  | fnPrimitive output' op => exact Or.inr ⟨output', op, rfl⟩
  | _ => cases shape

private abbrev RuntimeResult := Option (Return ExeVal)

private def validatePrimitive (output : Binder n .typ) (op : (input : String) → Val n)
    (repr : String) (captured : ExeBindings) : Rec (Return ExeVal) := λ fuel =>
  let malformed : Return ExeVal := .corrupted .malformedFnPrimitive
  let bindings := captured.asCompilerBindings
  withResult (resolveType (output.apply .only) (bindings.set (n + 1) (uncaptured (.TLit : Typ n))) fuel)
    malformed (λ resolved =>
      let value := op repr
      withResult (value.asTrm.infer bindings fuel) malformed (λ actual =>
        (actual.subtype (uncaptured resolved) .empty fuel).map (λ accepted =>
          if accepted then .some ⟨n, value, captured⟩ else malformed)))

private inductive Application : Type 2 where
  | beta {index} (body : Trm index) (bindings : ExeBindings)
  | primitive (validate : Rec (Return ExeVal))

private def prepareCall (callee argument : ExeVal) : Option Application :=
  match callee with
  | ⟨context, .fn _ body, captured⟩ => some (.beta (body.apply .only) (captured.set (context + 1) argument))
  | ⟨_, .fnPrimitive output op, captured⟩ =>
    match argument.value with
    | .lit repr => some (.primitive (validatePrimitive output op repr captured))
    | _ => none
  | _ => none

/-- Evaluate without a typing premise, preserving the first stuck or corrupted result in CBV order. -/
def evalCBV {n} (self : Trm n) (bindings : ExeBindings) (validationFuel : Nat) :
    Rec RuntimeResult := λ fuel =>
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    match self with
    | .pure (.val value) => .yield (some (.some ⟨n, value, bindings⟩))
    | .pure (.ref _ under) => .yield ((bindings under.sourceIndex.down).map .some)
    | .apply fn arg =>
      let next (part : Trm n) (proceed : (value : ExeVal) → Rec.Outcome RuntimeResult) :=
        (evalCBV part bindings validationFuel fuel).flatMap (λ
          | some (.some value) => proceed value
          | other => .yield other)
      next fn (λ callee => next arg (λ argument =>
        match prepareCall callee argument with
        | some (.beta body captured) => evalCBV body captured validationFuel fuel
        | some (.primitive validate) => (validate validationFuel).map some
        | none => .yield none))
termination_by structural fuel => fuel

private def preservesTyping (self : Trm n) (bindings : ExeBindings) (value : ExeVal) : Prop :=
  ∀ {typ}, (typed : HasType bindings .empty self typ) → HasType value.captured .empty value.value.asTrm typ

private abbrev hasSomeType (self : Trm n) (bindings : ExeBindings) : Prop :=
  ∃ typ, HasType bindings .empty self typ

variable {bindings} {fn arg : Trm n}

/-- Invert typing to recover a closed reference's stored value or an application's typed operands. -/
private theorem typingParts {context} {term : Trm n} (typed : HasType bindings context term typ)
    (closed : context = .empty) :
    match term with
    | .pure (.ref _ under) =>
      ∃ value, bindings under.sourceIndex.down = some value ∧ HasType value.captured .empty value.value.asTrm typ
    | .apply fn arg => hasSomeType fn bindings ∧ hasSomeType arg bindings
    | _ => True := by
  revert closed
  induction typed using @HasType.rec
    (motive_1 := λ _ _ _ _ => True)
    (motive_2 := λ _ _ _ _ _ _ => True)
    (motive_3 := λ _ _ _ _ => True)
    (motive_4 := λ _ _ _ _ _ _ _ _ => True) with
  | typing_var _ found =>
    intro closed
    rw [closed] at found
    cases found
  | typing_runtime found valueTyped _ => exact λ _ => ⟨_, found, valueTyped⟩
  | typing_app fnTyped argTyped _ _ _ _
  | typing_app_bot fnTyped argTyped _ _ =>
    intro closed
    cases closed
    exact ⟨⟨_, fnTyped⟩, ⟨_, argTyped⟩⟩
  | @typing_and _ _ _ term _ _ _ _ left right =>
    intro closed
    cases term with
    | apply => exact left closed
    | pure value =>
      cases value with
      | val => trivial
      | ref =>
        obtain ⟨value, found, firstTyped⟩ := left closed
        obtain ⟨_, other, secondTyped⟩ := right closed
        cases Option.some.inj (found.symm.trans other)
        exact ⟨value, found, .typing_and firstTyped secondTyped⟩
  | @typing_sub _ _ _ term _ _ _ sub typed _ =>
    intro closed
    cases term with
    | apply => exact typed closed
    | pure value =>
      cases value with
      | val => trivial
      | ref =>
        obtain ⟨value, found, valueTyped⟩ := typed closed
        exact ⟨value, found, .typing_sub valueTyped (closed ▸ sub)⟩
  | _ =>
    first
    | exact True.intro
    | exact λ _ => True.intro

private theorem lookupPreserves {source : Parameters} {carrier}
    {under : source.Under (SerialParams n)} {found}
    (lookup : bindings under.sourceIndex.down = found) (typed : hasSomeType (.pure (.ref carrier under)) bindings) :
    found.elim False (preservesTyping (.pure (.ref carrier under)) bindings) := by
  cases found with
  | none =>
    obtain ⟨_, typed⟩ := typed
    obtain ⟨_, present, _⟩ := typingParts typed rfl
    cases lookup.symm.trans present
  | some value =>
    intro _ refTyped
    obtain ⟨_, present, valueTyped⟩ := typingParts refTyped rfl
    cases Option.some.inj (lookup.symm.trans present)
    exact valueTyped

private theorem applyParts (typed : hasSomeType (.apply fn arg) bindings) :
    hasSomeType fn bindings ∧ hasSomeType arg bindings := by
  obtain ⟨_, typed⟩ := typed
  exact typingParts typed rfl

/-- Typed operands determine a runtime call and preserve the application type through beta or primitive validation. -/
private theorem applyPreserves {callee argument call}
    (fnSafe : preservesTyping fn bindings callee)
    (argSafe : preservesTyping arg bindings argument)
    (prepared : prepareCall callee argument = call) (typed : hasSomeType (.apply fn arg) bindings) :
    match (generalizing := false) call with
    | none => False
    | some (.beta body captured) =>
      ∀ {typ}, (typed : HasType bindings .empty (.apply fn arg) typ) → HasType captured .empty body typ
    | some (.primitive validate) =>
      ∀ (result : Return ExeVal) {budget} (_validated : validate budget = .yield result),
        result.isSafe (preservesTyping (.apply fn arg) bindings) := sorry

/-- Every recursive call certifies its value at each type of the input. -/
private def evalValue {n} (self : Trm n) (bindings : ExeBindings) (validationFuel : Nat)
    (typed : hasSomeType self bindings) : Rec (Return { value : ExeVal // preservesTyping self bindings value }) :=
  λ fuel =>
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    match self with
    | .pure (.val value) => .yield (.some ⟨⟨n, value, bindings⟩, λ valueTyped => valueTyped⟩)
    | .pure (.ref _ under) =>
      let found := bindings under.sourceIndex.down
      match found, lookupPreserves (found := found) rfl typed with
      | some value, preserves => .yield (.some ⟨value, preserves⟩)
      | none, impossible => False.elim impossible
    | .apply fn arg =>
      let parts := applyParts typed
      let next (part : Trm n) (partTyped : hasSomeType part bindings)
          (proceed : (value : { value : ExeVal // preservesTyping part bindings value }) →
            Rec.Outcome (Return { value : ExeVal // preservesTyping (.apply fn arg) bindings value })) :=
        (evalValue part bindings validationFuel partTyped fuel).flatMap (λ
          | .corrupted reason => .yield (.corrupted reason)
          | .some result => proceed result)
      next fn parts.1 (λ callee => next arg parts.2 (λ argument =>
        let call := prepareCall callee.val argument.val
        match call, applyPreserves callee.property argument.property (call := call) rfl typed with
        | none, impossible => False.elim impossible
        | some (.beta body captured), preserves =>
          let bodyTyped := typed.imp (λ _ appTyped => preserves appTyped)
          (evalValue body captured validationFuel bodyTyped fuel).map (·.map (λ result =>
            ⟨result.val, λ appTyped => result.property (preserves appTyped)⟩))
        | some (.primitive validate), preserves =>
          match validated : validate validationFuel with
          | .outOfFuel => .outOfFuel
          | .yield (.corrupted reason) => .yield (.corrupted reason)
          | .yield (.some value) => .yield (.some ⟨value, preserves (.some value) validated⟩)))
termination_by structural fuel => fuel

/-- Erasing certificates from `evalValue` matches uncertified `evalCBV` at every fuel budget. -/
private theorem evalValueErases {validationFuel} {self : Trm n} (typed : hasSomeType self bindings) :
    (evalValue self bindings validationFuel typed fuel).map (λ result => some (result.map Subtype.val)) =
      evalCBV self bindings validationFuel fuel := by
  induction fuel generalizing n self bindings with
  | zero => rfl
  | succ fuel ih =>
    cases self with
    | pure source =>
      cases source with
      | val _ => rfl
      | ref _ _ =>
        dsimp only [evalValue, evalCBV]
        split
        · next _ _ hFound _ =>
          rw [hFound]
          rfl
        · next impossible _ _ => exact impossible.elim
    | apply fn arg =>
      dsimp only [evalValue, evalCBV]
      rw [← ih (applyParts typed).1]
      cases evalValue fn bindings validationFuel (applyParts typed).1 fuel with
      | outOfFuel => rfl
      | yield fnResult =>
        cases fnResult with
        | corrupted _ => rfl
        | some callee =>
          rw [← ih (applyParts typed).2]
          cases evalValue arg bindings validationFuel (applyParts typed).2 fuel with
          | outOfFuel => rfl
          | yield argResult =>
            cases argResult with
            | corrupted _ => rfl
            | some argument =>
              dsimp only [Rec.Outcome.flatMap]
              conv => rhs; dsimp only [Rec.Outcome.map, Rec.Outcome.flatMap, Return.map]
              split
              · next impossible _ _ => exact impossible.elim
              · next body captured preserves hCall _ =>
                rw [hCall]
                dsimp only
                rw [← ih (typed.imp (λ _ appTyped => preserves appTyped))]
                cases evalValue body captured validationFuel (typed.imp (λ _ appTyped => preserves appTyped)) fuel with
                | outOfFuel => rfl
                | yield bodyResult => cases bodyResult <;> rfl
              · next validate _ hCall _ =>
                rw [hCall]
                dsimp only
                split <;> simp only [*, Rec.Outcome.map] <;> rfl

/-- `more` preserves any yielded outcome of `less`. -/
private def refines {T : Type u} (less more : Rec.Outcome T) : Prop :=
  ∀ (value : T) (_yielded : less = .yield value), more = .yield value

/-- Every outcome refines itself. -/
private theorem refinesRefl {T : Type u} {outcome : Rec.Outcome T} : refines outcome outcome :=
  λ _ yielded => yielded

/-- A binary outcome combiner preserves refinement in both operands. -/
private def monotoneMerge {T : Type u}
    (merge : (first : Rec.Outcome T) → (rest : Unit → Rec.Outcome T) → Rec.Outcome T) : Prop :=
  ∀ {left₁ left₂ right₁ right₂}
    (_left : refines left₁ left₂) (_right : refines (right₁ ()) (right₂ ())),
    refines (merge left₁ right₁) (merge left₂ right₂)

/-- `Rec.Outcome.map` preserves refinement. -/
private theorem refinesMap {T : Type u} {R : Type v} {left right} {fn : (value : T) → R}
    (step : refines left right) : refines (left.map fn) (right.map fn) := by
  intro value yielded
  cases left with
  | outOfFuel => cases yielded
  | yield result =>
    rw [step result rfl]
    exact yielded

/-- `Rec.Outcome.flatMap` preserves refinement when both outer and inner computations do. -/
private theorem refinesFlatMap {T : Type u} {R : Type v} {left right}
    {next₁ next₂ : (value : T) → Rec.Outcome R}
    (outer : refines left right) (inner : ∀ (value : T), refines (next₁ value) (next₂ value)) :
    refines (left.flatMap next₁) (right.flatMap next₂) := by
  intro value yielded
  cases left with
  | outOfFuel => cases yielded
  | yield result =>
    rw [outer result rfl]
    exact inner result value yielded

/-- `withResult` preserves refinement through its optional continuation. -/
private theorem refinesWithResult {T R : Type 2} {left right absent}
    {next₁ next₂ : (value : T) → Rec.Outcome R}
    (outer : refines left right) (inner : ∀ (value : T), refines (next₁ value) (next₂ value)) :
    refines (withResult left absent next₁) (withResult right absent next₂) := by
  unfold withResult
  exact refinesFlatMap outer (λ value => by
    cases value with
    | none => exact refinesRefl
    | some result => exact inner result)

/-- `CompilerTyp.combine` preserves refinement whenever `BEq` implies propositional equality. -/
private theorem refinesCombine {T : Type u} [BEq T] (eqOfBeq : ∀ {a b : T} (_eq : (a == b) = true), a = b)
    (shortCircuit : T) : monotoneMerge (CompilerTyp.combine shortCircuit) := by
  intro left₁ left₂ right₁ right₂ leftRef rightRef value yielded
  dsimp only [CompilerTyp.combine] at yielded ⊢
  cases left₁ with
  | yield a =>
    rw [leftRef a rfl]
    by_cases hEq : (a == shortCircuit) = true
    · simp only [hEq, ↓reduceIte] at yielded ⊢
      exact yielded
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at yielded ⊢
      exact rightRef value yielded
  | outOfFuel =>
    cases hR : right₁ () with
    | outOfFuel => rw [hR] at yielded; cases yielded
    | yield a =>
      rw [hR] at yielded
      by_cases hEq : (a == shortCircuit) = true
      · simp only [hEq, ↓reduceIte] at yielded
        cases Rec.Outcome.yield.inj yielded
        have hR2 := rightRef value hR
        cases left₂ with
        | outOfFuel => simp only [hR2, hEq, ↓reduceIte]
        | yield b =>
          by_cases hEqB : (b == shortCircuit) = true
          · simp only [hEqB, ↓reduceIte]
            rw [eqOfBeq hEqB, eqOfBeq hEq]
          · simp only [hEqB, Bool.false_eq_true, ↓reduceIte, hR2]
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at yielded
        cases yielded

/-- `mergeResults` preserves refinement in both union and intersection modes. -/
private theorem refinesMergeResults {T : Type 2} (union : Bool) (merge : (left right : T) → T) :
    monotoneMerge (mergeResults union merge) := by
  intro left₁ left₂ right₁ right₂ leftRef rightRef value yielded
  dsimp only [mergeResults] at yielded ⊢
  cases left₁ with
  | yield a =>
    rw [leftRef a rfl]
    cases a with
    | none =>
      cases union
      · exact rightRef value yielded
      · exact yielded
    | some a =>
      cases hR : right₁ () with
      | outOfFuel => rw [hR] at yielded; cases yielded
      | yield b =>
        rw [hR] at yielded
        rw [rightRef b hR]
        exact yielded
  | outOfFuel =>
    cases hR : right₁ () with
    | outOfFuel => rw [hR] at yielded; cases yielded
    | yield b =>
      rw [hR] at yielded
      cases b with
      | some _ => cases yielded
      | none =>
        cases union with
        | false => cases yielded
        | true =>
          rw [rightRef none hR]
          cases left₂ with
          | outOfFuel => exact yielded
          | yield a =>
            cases a with
            | none => exact yielded
            | some _ => exact yielded

/-- `BEq` on `ULift Bool` implies propositional equality. -/
private theorem subtypingEqOfBeq {a b : CompilerTyp.Subtyping} (eq : (a == b) = true) : a = b := by
  cases a with
  | up a =>
    cases b with
    | up b =>
      cases a <;> cases b <;> first | rfl | cases eq

/-- Fuel-monotonicity invariant for `CompilerTyp.project` at fuel budget `less`. -/
private abbrev projectMonoAt (less : Nat) : Prop :=
  ∀ {more} (_le : less ≤ more) {T : Type 2} (self : CompilerTyp) (context bounds : NatBindings CompilerTyp)
    (head₁ head₂ : (typ : CompilerTyp) → Rec.Outcome (Option T))
    (_headRef : ∀ (typ : CompilerTyp), refines (head₁ typ) (head₂ typ))
    (merge : (union : Bool) → (left right : T) → T) (members : Bool),
    refines (CompilerTyp.project self context bounds head₁ merge members less)
      (CompilerTyp.project self context bounds head₂ merge members more)

/-- Fuel-monotonicity invariant for `CompilerTyp.withSelection` at fuel budget `less`. -/
private abbrev withSelectionMonoAt (less : Nat) : Prop :=
  ∀ {more} (_le : less ≤ more) {k} {T : Type 2} (value : Pure k)
    (captured context bounds : NatBindings CompilerTyp) (absent : T)
    (use₁ use₂ : (interval : CompilerTyp.MemberInterval) → Rec.Outcome T)
    (_useRef : ∀ (interval : CompilerTyp.MemberInterval), refines (use₁ interval) (use₂ interval))
    (alternatives : Option ((first : Rec.Outcome T) → (rest : Unit → Rec.Outcome T) → Rec.Outcome T))
    (_altMono : ∀ (merge : (first : Rec.Outcome T) → (rest : Unit → Rec.Outcome T) → Rec.Outcome T)
      (_some : alternatives = some merge), monotoneMerge merge),
    refines (CompilerTyp.withSelection value captured context bounds absent use₁ less alternatives)
      (CompilerTyp.withSelection value captured context bounds absent use₂ more alternatives)

/-- Fuel-monotonicity invariant for `CompilerTyp.splitLattice` at fuel budget `less`. -/
private abbrev splitLatticeMonoAt (less : Nat) : Prop :=
  ∀ {more} (_le : less ≤ more) (self : CompilerTyp) (context bounds : NatBindings CompilerTyp) (union : Bool)
    (check₁ check₂ : (left right : CompilerTyp) → Rec.Outcome CompilerTyp.Subtyping)
    (_checkRef : ∀ (left right : CompilerTyp), refines (check₁ left right) (check₂ left right)),
    refines (CompilerTyp.splitLattice self context bounds union check₁ less)
      (CompilerTyp.splitLattice self context bounds union check₂ more)

/-- Fuel-monotonicity invariant for `CompilerTyp.subtypeWith` at fuel budget `less`. -/
private abbrev subtypeWithMonoAt (less : Nat) : Prop :=
  ∀ {more} (_le : less ≤ more) (self upper : CompilerTyp) (context scope bounds : NatBindings CompilerTyp),
    refines (CompilerTyp.subtypeWith self upper context scope bounds less)
      (CompilerTyp.subtypeWith self upper context scope bounds more)

/-- Fuel-monotonicity invariant for `CompilerTyp.viaBounds.emit` at fuel budget `less`. -/
private abbrev emitMonoAt (less : Nat) : Prop :=
  ∀ {more} (_le : less ≤ more) {T : Type 2} (context remaining : NatBindings CompilerTyp) (empty : T)
    (merge : (first : Rec.Outcome T) → (rest : Unit → Rec.Outcome T) → Rec.Outcome T)
    (_mergeMono : monotoneMerge merge)
    (use₁ use₂ : (lower upper : CompilerTyp) → (rem : NatBindings CompilerTyp) → Rec.Outcome T)
    (_useRef : ∀ (lower upper : CompilerTyp) (rem : NatBindings CompilerTyp),
      refines (use₁ lower upper rem) (use₂ lower upper rem))
    (declared : Bool) (lower upper : CompilerTyp),
    refines (CompilerTyp.viaBounds.emit context empty merge use₁ declared remaining lower upper less)
      (CompilerTyp.viaBounds.emit context empty merge use₂ declared remaining lower upper more)

/-- Bundled fuel-monotonicity invariants for the mutually recursive search helpers in `Infer.lean`. -/
private structure searchMonoAt (less : Nat) : Prop where
  project : projectMonoAt less
  memberBounds : ∀ {more} (_le : less ≤ more) (self : CompilerTyp) (context bounds : NatBindings CompilerTyp),
    refines (CompilerTyp.memberBounds self context bounds less) (CompilerTyp.memberBounds self context bounds more)
  applyFnType : ∀ {more} (_le : less ≤ more) {T : Type 2} (self : CompilerTyp) (context bounds : NatBindings CompilerTyp)
    (apply₁ apply₂ : (input output : CompilerTyp) → Rec.Outcome (Option T))
    (_applyRef : ∀ (input output : CompilerTyp), refines (apply₁ input output) (apply₂ input output))
    (merge : (union : Bool) → (left right : T) → T) (bottom : T),
    refines (CompilerTyp.applyFnType self context bounds apply₁ merge bottom less)
      (CompilerTyp.applyFnType self context bounds apply₂ merge bottom more)
  withSelection : withSelectionMonoAt less
  splitLattice : splitLatticeMonoAt less
  subtypeWith : subtypeWithMonoAt less
  emit : emitMonoAt less
  viaBounds : ∀ {more} (_le : less ≤ more) {T : Type 2} (context bounds : NatBindings CompilerTyp) (empty : T)
    (merge : (first : Rec.Outcome T) → (rest : Unit → Rec.Outcome T) → Rec.Outcome T)
    (_mergeMono : monotoneMerge merge)
    (use₁ use₂ : (lower upper : CompilerTyp) → (rem : NatBindings CompilerTyp) → Rec.Outcome T)
    (_useRef : ∀ (lower upper : CompilerTyp) (rem : NatBindings CompilerTyp),
      refines (use₁ lower upper rem) (use₂ lower upper rem))
    (declared : Bool) (candidates : NatBindings CompilerTyp),
    refines (CompilerTyp.viaBounds context bounds empty merge use₁ less declared candidates)
      (CompilerTyp.viaBounds context bounds empty merge use₂ more declared candidates)

/-- Derive the wrapper fields (`memberBounds`, `applyFnType`, `viaBounds`) from the core five at any fuel level. -/
private theorem searchMonoAt.build {less}
    (project : projectMonoAt less) (withSelection : withSelectionMonoAt less)
    (splitLattice : splitLatticeMonoAt less) (subtypeWith : subtypeWithMonoAt less)
    (emit : emitMonoAt less) : searchMonoAt less := by
  have mb : ∀ {more} (_le : less ≤ more) (self : CompilerTyp) (context bounds : NatBindings CompilerTyp),
      refines (CompilerTyp.memberBounds self context bounds less) (CompilerTyp.memberBounds self context bounds more) := by
    intro more hLe self context bounds
    unfold CompilerTyp.memberBounds
    exact project hLe _ _ _ _ _ (λ _ => refinesRefl) _ true
  refine ⟨project, mb, ?_, withSelection, splitLattice, subtypeWith, emit, ?_⟩
  · intro more hLe T self context bounds apply₁ apply₂ applyRef merge bottom
    unfold CompilerTyp.applyFnType
    exact project hLe _ _ _ _ _ (λ typ => by
      dsimp only
      cases typ.value with
      | TFn input output => exact applyRef _ _
      | _ => exact refinesRefl) merge false
  · intro more hLe T context bounds empty merge mergeMono use₁ use₂ useRef declared candidates
    induction candidates with
    | empty =>
      intro value yielded
      unfold CompilerTyp.viaBounds at yielded ⊢
      exact yielded
    | set previous index entry ih =>
      unfold CompilerTyp.viaBounds
      exact mergeMono
        (refinesWithResult (mb hLe _ _ _) (λ iv => emit hLe context _ empty merge mergeMono use₁ use₂ useRef declared iv.1 iv.2))
        ih

/-- All mutually recursive search helpers in `Infer.lean` are monotone in their fuel budget. -/
private theorem mutualSearchMonotone (less : Nat) : searchMonoAt less := by
  induction less with
  | zero =>
    apply searchMonoAt.build
    · intro _ _ _ _ _ _ _ _ _ _ _ _ yielded; unfold CompilerTyp.project at yielded; cases yielded
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ yielded; unfold CompilerTyp.withSelection at yielded; cases yielded
    · intro _ _ _ _ _ _ _ _ _ _ yielded; unfold CompilerTyp.splitLattice at yielded; cases yielded
    · intro _ _ _ _ _ _ _ _ yielded; unfold CompilerTyp.subtypeWith at yielded; cases yielded
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ yielded; unfold CompilerTyp.viaBounds.emit at yielded; cases yielded
  | succ k ih =>
    have combT : monotoneMerge (CompilerTyp.combine (⟨true⟩ : CompilerTyp.Subtyping)) :=
      refinesCombine subtypingEqOfBeq ⟨true⟩
    have combF : monotoneMerge (CompilerTyp.combine (⟨false⟩ : CompilerTyp.Subtyping)) :=
      refinesCombine subtypingEqOfBeq ⟨false⟩
    apply searchMonoAt.build
    · intro more hLe T self context bounds head₁ head₂ headRef merge members
      cases more with
      | zero => cases hLe
      | succ more =>
        have hLe' : k ≤ more := Nat.le_of_succ_le_succ hLe
        unfold CompilerTyp.project
        dsimp only
        have hDirect : refines
            (match self.value with
              | .TOnlySelection value =>
                CompilerTyp.withSelection value self.captured context bounds none
                  (λ (_, upper) => CompilerTyp.project upper context bounds head₁ merge members k) k
              | .TAnd left right =>
                mergeResults false (merge false) (CompilerTyp.project { self with value := left } context bounds head₁ merge members k)
                  (λ _ => CompilerTyp.project { self with value := right } context bounds head₁ merge members k)
              | .TOr left right =>
                mergeResults true (merge true) (CompilerTyp.project { self with value := left } context bounds head₁ merge members k)
                  (λ _ => CompilerTyp.project { self with value := right } context bounds head₁ merge members k)
              | _ => head₁ self)
            (match self.value with
              | .TOnlySelection value =>
                CompilerTyp.withSelection value self.captured context bounds none
                  (λ (_, upper) => CompilerTyp.project upper context bounds head₂ merge members more) more
              | .TAnd left right =>
                mergeResults false (merge false) (CompilerTyp.project { self with value := left } context bounds head₂ merge members more)
                  (λ _ => CompilerTyp.project { self with value := right } context bounds head₂ merge members more)
              | .TOr left right =>
                mergeResults true (merge true) (CompilerTyp.project { self with value := left } context bounds head₂ merge members more)
                  (λ _ => CompilerTyp.project { self with value := right } context bounds head₂ merge members more)
              | _ => head₂ self) := by
          rcases self with ⟨selfN, selfVal, selfCap⟩
          cases selfVal with
          | TOnlySelection value =>
            exact ih.withSelection hLe' value selfCap context bounds none _ _
              (λ iv => ih.project hLe' iv.2 context bounds head₁ head₂ headRef merge members) none (λ _ h => by cases h)
          | TAnd left right =>
            exact refinesMergeResults false (merge false)
              (ih.project hLe' _ context bounds head₁ head₂ headRef merge members)
              (ih.project hLe' _ context bounds head₁ head₂ headRef merge members)
          | TOr left right =>
            exact refinesMergeResults true (merge true)
              (ih.project hLe' _ context bounds head₁ head₂ headRef merge members)
              (ih.project hLe' _ context bounds head₁ head₂ headRef merge members)
          | _ => exact headRef _
        apply refinesFlatMap
        · cases members with
          | false =>
            simp only [Bool.not_false, ↓reduceIte]
            exact refinesRefl
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact ih.viaBounds hLe' context bounds ⟨false⟩ _ combT _ _
              (λ _ upper _ => refinesMap (ih.project hLe' upper context .empty head₁ head₂ headRef merge true)) true bounds
        · intro mayInherit
          cases mayInherit.down with
          | false =>
            simp only [Bool.not_false, ↓reduceIte]
            exact hDirect
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact refinesMergeResults false (merge false) hDirect
              (ih.viaBounds hLe' context bounds none _ (refinesMergeResults false (merge false)) _ _
                (λ lower upper remaining => by
                  unfold andThen
                  exact refinesWithResult (ih.project hLe' upper context remaining head₁ head₂ headRef merge members)
                    (λ _ => refinesMap (ih.subtypeWith hLe' self lower context remaining remaining)))
                false bounds)
    · intro more hLe m' T value captured context bounds absent use₁ use₂ useRef alternatives altMono
      cases more with
      | zero => cases hLe
      | succ more =>
        have hLe' : k ≤ more := Nat.le_of_succ_le_succ hLe
        unfold CompilerTyp.withSelection
        dsimp only
        have hRead (owner : CompilerTyp) (candidates : NatBindings CompilerTyp) :
            refines (withResult (CompilerTyp.memberBounds owner context candidates k) absent use₁)
              (withResult (CompilerTyp.memberBounds owner context candidates more) absent use₂) :=
          refinesWithResult (ih.memberBounds hLe' owner context candidates) useRef
        have hInherit (owner : CompilerTyp) :
            refines
              (match (generalizing := false) bounds, alternatives with
                | .set _ _ _, some merge =>
                  merge (withResult (CompilerTyp.memberBounds owner context .empty k) absent use₁)
                    (λ _ => withResult (CompilerTyp.memberBounds owner context bounds k) absent use₁)
                | _, _ => withResult (CompilerTyp.memberBounds owner context bounds k) absent use₁)
              (match (generalizing := false) bounds, alternatives with
                | .set _ _ _, some merge =>
                  merge (withResult (CompilerTyp.memberBounds owner context .empty more) absent use₂)
                    (λ _ => withResult (CompilerTyp.memberBounds owner context bounds more) absent use₂)
                | _, _ => withResult (CompilerTyp.memberBounds owner context bounds more) absent use₂) := by
          cases bounds with
          | empty => exact hRead owner .empty
          | set _ _ _ =>
            cases alternatives with
            | none => exact hRead owner _
            | some merge => exact altMono merge rfl (hRead owner .empty) (hRead owner _)
        cases value with
        | val val =>
          cases val with
          | onlyTypeDef typ => dsimp only; exact hInherit _
          | _ => dsimp only; exact refinesRefl
        | ref _ under =>
          dsimp only
          cases captured under.sourceIndex.down with
          | some typ => dsimp only; exact hRead typ .empty
          | none =>
            dsimp only
            cases context under.sourceIndex.down with
            | some typ => dsimp only; exact hInherit typ
            | none => dsimp only; exact refinesRefl
    · intro more hLe self context bounds union check₁ check₂ checkRef
      cases more with
      | zero => cases hLe
      | succ more =>
        have hLe' : k ≤ more := Nat.le_of_succ_le_succ hLe
        unfold CompilerTyp.splitLattice
        dsimp only
        have hSplit (headUnion : Bool) (left right : Typ self.n) :
            refines
              (if union == headUnion then check₁ { self with value := left } { self with value := right }
                else CompilerTyp.combine ⟨true⟩
                  (CompilerTyp.splitLattice { self with value := left } context bounds union
                    (λ first second => check₁ (CompilerTyp.mergeTypes headUnion first { self with value := right })
                      (CompilerTyp.mergeTypes headUnion second { self with value := right })) k)
                  (λ _ => CompilerTyp.splitLattice { self with value := right } context bounds union
                    (λ first second => check₁ (CompilerTyp.mergeTypes headUnion first { self with value := left })
                      (CompilerTyp.mergeTypes headUnion second { self with value := left })) k))
              (if union == headUnion then check₂ { self with value := left } { self with value := right }
                else CompilerTyp.combine ⟨true⟩
                  (CompilerTyp.splitLattice { self with value := left } context bounds union
                    (λ first second => check₂ (CompilerTyp.mergeTypes headUnion first { self with value := right })
                      (CompilerTyp.mergeTypes headUnion second { self with value := right })) more)
                  (λ _ => CompilerTyp.splitLattice { self with value := right } context bounds union
                    (λ first second => check₂ (CompilerTyp.mergeTypes headUnion first { self with value := left })
                      (CompilerTyp.mergeTypes headUnion second { self with value := left })) more)) := by
          cases union == headUnion with
          | true =>
            simp only [↓reduceIte]
            exact checkRef _ _
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact combT
              (ih.splitLattice hLe' _ context bounds union _ _ (λ first second => checkRef _ _))
              (ih.splitLattice hLe' _ context bounds union _ _ (λ first second => checkRef _ _))
        rcases self with ⟨selfN, selfVal, selfCap⟩
        cases selfVal with
        | TOr left right => dsimp only; exact hSplit true left right
        | TAnd left right => dsimp only; exact hSplit false left right
        | TOnlySelection value =>
          dsimp only
          exact ih.withSelection hLe' value selfCap context bounds ⟨false⟩ _ _
            (λ iv => ih.splitLattice hLe' (if union then iv.2 else iv.1) context bounds union check₁ check₂ checkRef)
            (some (CompilerTyp.combine ⟨true⟩)) (λ _ h => by cases Option.some.inj h; exact combT)
        | _ => dsimp only; exact refinesRefl
    · intro more hLe self upper context scope bounds
      cases more with
      | zero => cases hLe
      | succ more =>
        have hLe' : k ≤ more := Nat.le_of_succ_le_succ hLe
        unfold CompilerTyp.subtypeWith
        dsimp only
        have hBoth (check₁ check₂ : (typ : CompilerTyp) → Rec.Outcome CompilerTyp.Subtyping)
            (checkRef : ∀ (typ : CompilerTyp), refines (check₁ typ) (check₂ typ)) (left right : CompilerTyp) :
            refines (CompilerTyp.combine ⟨false⟩ (check₁ left) (λ _ => check₁ right))
              (CompilerTyp.combine ⟨false⟩ (check₂ left) (λ _ => check₂ right)) :=
          combF (checkRef left) (checkRef right)
        have hMember (lower upperBound : Typ upper.n) :
            refines
              (withResult (CompilerTyp.memberBounds self context .empty k) ⟨false⟩ (λ (sourceLower, sourceUpper) =>
                CompilerTyp.combine ⟨false⟩
                  (CompilerTyp.subtypeWith { upper with value := lower } sourceLower context scope scope k)
                  (λ _ => CompilerTyp.subtypeWith sourceUpper { upper with value := upperBound } context scope scope k)))
              (withResult (CompilerTyp.memberBounds self context .empty more) ⟨false⟩ (λ (sourceLower, sourceUpper) =>
                CompilerTyp.combine ⟨false⟩
                  (CompilerTyp.subtypeWith { upper with value := lower } sourceLower context scope scope more)
                  (λ _ => CompilerTyp.subtypeWith sourceUpper { upper with value := upperBound } context scope scope more))) :=
          refinesWithResult (ih.memberBounds hLe' self context .empty) (λ iv =>
            combF (ih.subtypeWith hLe' _ iv.1 context scope scope) (ih.subtypeWith hLe' iv.2 _ context scope scope))
        have hFn (input : Typ upper.n) (output : Binder upper.n .typ) :
            let inputTyp := { upper with value := input }
            let fresh := CompilerTyp.freshIndex self.n self.captured context (CompilerTyp.scopeIndex upper)
            let alias := CompilerTyp.memberAlias fresh
            let target : CompilerTyp := ⟨upper.n + 1, output.apply .only, upper.captured⟩
            let scope' := scope.set fresh inputTyp
            refines
              (withResult (CompilerTyp.applyFnType self context .empty (λ domain body =>
                (CompilerTyp.subtypeWith inputTyp domain context scope scope k).map
                  (λ accepted => if accepted.down then some (CompilerTyp.instantiate body alias) else none))
                CompilerTyp.mergeTypes ⟨0, .TBot, .empty⟩ k) ⟨false⟩ (λ body =>
                  CompilerTyp.subtypeWith body (CompilerTyp.instantiate target alias) (context.set fresh inputTyp) scope' scope' k))
              (withResult (CompilerTyp.applyFnType self context .empty (λ domain body =>
                (CompilerTyp.subtypeWith inputTyp domain context scope scope more).map
                  (λ accepted => if accepted.down then some (CompilerTyp.instantiate body alias) else none))
                CompilerTyp.mergeTypes ⟨0, .TBot, .empty⟩ more) ⟨false⟩ (λ body =>
                  CompilerTyp.subtypeWith body (CompilerTyp.instantiate target alias) (context.set fresh inputTyp) scope' scope' more)) :=
          refinesWithResult
            (ih.applyFnType hLe' self context .empty _ _ (λ domain _ => refinesMap (ih.subtypeWith hLe' _ domain context scope scope)) _ _)
            (λ body => ih.subtypeWith hLe' body _ _ _ _)
        have hSide (typ : CompilerTyp) (source : Bool)
            (check₁ check₂ : (part : CompilerTyp) → Rec.Outcome CompilerTyp.Subtyping)
            (checkRef : ∀ (part : CompilerTyp), refines (check₁ part) (check₂ part)) :
            refines
              (match typ.value, source with
                | .TAnd left right, true
                | .TOr left right, false =>
                  CompilerTyp.combine ⟨true⟩ (check₁ { typ with value := left }) (λ _ =>
                    CompilerTyp.combine ⟨true⟩ (check₁ { typ with value := right }) (λ _ =>
                      CompilerTyp.splitLattice typ context bounds source (λ l r => CompilerTyp.combine ⟨false⟩ (check₁ l) (λ _ => check₁ r)) k))
                | .TOnlySelection value, _ =>
                  CompilerTyp.withSelection value typ.captured context bounds ⟨false⟩
                    (λ (lower, bound) => check₁ (if source then bound else lower)) k (some (CompilerTyp.combine ⟨true⟩))
                | _, _ => .yield ⟨false⟩)
              (match typ.value, source with
                | .TAnd left right, true
                | .TOr left right, false =>
                  CompilerTyp.combine ⟨true⟩ (check₂ { typ with value := left }) (λ _ =>
                    CompilerTyp.combine ⟨true⟩ (check₂ { typ with value := right }) (λ _ =>
                      CompilerTyp.splitLattice typ context bounds source (λ l r => CompilerTyp.combine ⟨false⟩ (check₂ l) (λ _ => check₂ r)) more))
                | .TOnlySelection value, _ =>
                  CompilerTyp.withSelection value typ.captured context bounds ⟨false⟩
                    (λ (lower, bound) => check₂ (if source then bound else lower)) more (some (CompilerTyp.combine ⟨true⟩))
                | _, _ => .yield ⟨false⟩) := by
          rcases typ with ⟨typN, typVal, typCap⟩
          cases typVal with
          | TAnd left right =>
            cases source with
            | true =>
              dsimp only
              exact combT (checkRef _) (combT (checkRef _)
                (ih.splitLattice hLe' _ context bounds true _ _ (λ l r => hBoth check₁ check₂ checkRef l r)))
            | false => exact refinesRefl
          | TOr left right =>
            cases source with
            | false =>
              dsimp only
              exact combT (checkRef _) (combT (checkRef _)
                (ih.splitLattice hLe' _ context bounds false _ _ (λ l r => hBoth check₁ check₂ checkRef l r)))
            | true => exact refinesRefl
          | TOnlySelection value =>
            dsimp only
            exact ih.withSelection hLe' value typCap context bounds ⟨false⟩ _ _
              (λ iv => checkRef (if source then iv.2 else iv.1))
              (some (CompilerTyp.combine ⟨true⟩)) (λ _ h => by cases Option.some.inj h; exact combT)
          | _ => exact refinesRefl
        have hSides := combT (right₁ := λ _ => _) (right₂ := λ _ => _)
          (hSide self true _ _ (λ part => ih.subtypeWith hLe' part upper context scope bounds))
          (hSide upper false _ _ (λ part => ih.subtypeWith hLe' self part context scope bounds))
        apply combT
        · rcases self with ⟨selfN, selfVal, selfCap⟩
          rcases upper with ⟨upperN, upperVal, upperCap⟩
          cases selfVal with
          | TBot => dsimp only; exact refinesRefl
          | TOr left right =>
            cases upperVal with
            | TTop => dsimp only; exact refinesRefl
            | _ => dsimp only; exact hBoth _ _ (λ part => ih.subtypeWith hLe' part _ context scope bounds) _ _
          | TOnlySelection lhs =>
            cases upperVal with
            | TTop => dsimp only; exact refinesRefl
            | TAnd left right => dsimp only; exact hBoth _ _ (λ part => ih.subtypeWith hLe' _ part context scope bounds) _ _
            | TOnlySelection rhs =>
              cases lhs with
              | ref _ left =>
                cases rhs with
                | ref _ right =>
                  dsimp only
                  split
                  · exact refinesRefl
                  · exact hSides
                | _ => dsimp only; exact hSides
              | _ => cases rhs <;> dsimp only <;> exact hSides
            | _ => dsimp only; exact hSides
          | _ =>
            cases upperVal with
            | TTop => dsimp only; exact refinesRefl
            | TAnd left right => dsimp only; exact hBoth _ _ (λ part => ih.subtypeWith hLe' _ part context scope bounds) _ _
            | TOnlyMember lower bound =>
              dsimp only
              first
              | exact hMember lower bound
              | exact combT (hMember lower bound) hSides
              | exact hSides
            | TFn input output =>
              dsimp only
              first
              | exact hFn input output
              | exact combT (hFn input output) hSides
              | exact hSides
            | TLit =>
              dsimp only
              first
              | exact refinesRefl
              | exact hSides
            | _ => dsimp only; exact hSides
        · exact ih.viaBounds hLe' context bounds ⟨false⟩ _ combT _ _
            (λ lower bound remaining => combF (right₁ := λ _ => _) (right₂ := λ _ => _)
              (ih.subtypeWith hLe' self lower context scope remaining)
              (ih.subtypeWith hLe' (CompilerTyp.mergeTypes false self bound) upper context scope remaining))
            false bounds
    · intro more hLe T context remaining empty merge mergeMono use₁ use₂ useRef declared lower upper
      cases more with
      | zero => cases hLe
      | succ more =>
        have hLe' : k ≤ more := Nat.le_of_succ_le_succ hLe
        unfold CompilerTyp.viaBounds.emit
        dsimp only
        have hBody :
            refines
              (if declared then use₁ lower upper remaining
                else merge (use₁ lower upper remaining) (λ _ =>
                  (CompilerTyp.subtypeWith lower upper context .empty .empty k).flatMap (λ good =>
                    if good.down then .yield empty else
                      withResult (CompilerTyp.memberBounds lower context remaining k) empty (λ (l₁, u₁) =>
                        withResult (CompilerTyp.memberBounds upper context remaining k) empty (λ (l₂, u₂) =>
                          (CompilerTyp.subtypeWith l₁ u₁ context remaining remaining k).flatMap (λ consistent =>
                            if !consistent.down then .yield empty else
                              let invert (source target witness : CompilerTyp) :=
                                (match lower.value with
                                  | .TOnlyMember _ _ => Rec.Outcome.yield (⟨true⟩ : CompilerTyp.Subtyping)
                                  | _ => CompilerTyp.subtypeWith (CompilerTyp.exactMember witness) lower context remaining remaining k).flatMap
                                  (λ accepted => if accepted.down then
                                    CompilerTyp.viaBounds.emit context empty merge use₁ declared remaining source target k
                                    else .yield empty)
                              merge (invert u₁ u₂ u₁) (λ _ => invert l₂ l₁ l₁)))))))
              (if declared then use₂ lower upper remaining
                else merge (use₂ lower upper remaining) (λ _ =>
                  (CompilerTyp.subtypeWith lower upper context .empty .empty more).flatMap (λ good =>
                    if good.down then .yield empty else
                      withResult (CompilerTyp.memberBounds lower context remaining more) empty (λ (l₁, u₁) =>
                        withResult (CompilerTyp.memberBounds upper context remaining more) empty (λ (l₂, u₂) =>
                          (CompilerTyp.subtypeWith l₁ u₁ context remaining remaining more).flatMap (λ consistent =>
                            if !consistent.down then .yield empty else
                              let invert (source target witness : CompilerTyp) :=
                                (match lower.value with
                                  | .TOnlyMember _ _ => Rec.Outcome.yield (⟨true⟩ : CompilerTyp.Subtyping)
                                  | _ => CompilerTyp.subtypeWith (CompilerTyp.exactMember witness) lower context remaining remaining more).flatMap
                                  (λ accepted => if accepted.down then
                                    CompilerTyp.viaBounds.emit context empty merge use₂ declared remaining source target more
                                    else .yield empty)
                              merge (invert u₁ u₂ u₁) (λ _ => invert l₂ l₁ l₁))))))) := by
          cases declared with
          | true =>
            simp only [↓reduceIte]
            exact useRef lower upper remaining
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            apply mergeMono (useRef lower upper remaining)
            apply refinesFlatMap (ih.subtypeWith hLe' lower upper context .empty .empty)
            intro good
            cases good.down with
            | true => simp only [↓reduceIte]; exact refinesRefl
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              apply refinesWithResult (ih.memberBounds hLe' lower context remaining)
              intro iv₁
              apply refinesWithResult (ih.memberBounds hLe' upper context remaining)
              intro iv₂
              apply refinesFlatMap (ih.subtypeWith hLe' iv₁.1 iv₁.2 context remaining remaining)
              intro consistent
              cases consistent.down with
              | false => simp only [Bool.not_false, ↓reduceIte]; exact refinesRefl
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                have hInvert (source target witness : CompilerTyp) :
                    refines
                      ((match lower.value with
                        | .TOnlyMember _ _ => Rec.Outcome.yield (⟨true⟩ : CompilerTyp.Subtyping)
                        | _ => CompilerTyp.subtypeWith (CompilerTyp.exactMember witness) lower context remaining remaining k).flatMap
                        (λ accepted => if accepted.down then
                          CompilerTyp.viaBounds.emit context empty merge use₁ false remaining source target k
                          else .yield empty))
                      ((match lower.value with
                        | .TOnlyMember _ _ => Rec.Outcome.yield (⟨true⟩ : CompilerTyp.Subtyping)
                        | _ => CompilerTyp.subtypeWith (CompilerTyp.exactMember witness) lower context remaining remaining more).flatMap
                        (λ accepted => if accepted.down then
                          CompilerTyp.viaBounds.emit context empty merge use₂ false remaining source target more
                          else .yield empty)) := by
                  apply refinesFlatMap
                  · rcases lower with ⟨_, lowerVal, _⟩
                    cases lowerVal <;> dsimp only <;> first
                      | exact refinesRefl
                      | exact ih.subtypeWith hLe' (CompilerTyp.exactMember witness) _ context remaining remaining
                  · intro accepted
                    cases accepted.down with
                    | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact refinesRefl
                    | true => simp only [↓reduceIte]; exact ih.emit hLe' context remaining empty merge mergeMono use₁ use₂ useRef false source target
                exact mergeMono (hInvert iv₁.2 iv₂.2 iv₁.2) (hInvert iv₂.1 iv₁.1 iv₁.1)
        rcases lower with ⟨_, lowerVal, _⟩
        rcases upper with ⟨_, upperVal, _⟩
        cases lowerVal <;> cases upperVal <;> dsimp only <;> first | exact refinesRefl | exact hBody

/-- Any binding looked up in `NatBindings CompilerTyp` is strictly smaller than the map itself. -/
private theorem bindingsGetSizeOf {entries index value}
    (found : (entries : NatBindings CompilerTyp) index = some value) : sizeOf value < sizeOf entries := by
  induction entries with
  | empty => cases found
  | set previous key entry ih =>
    change (if key = index then some entry else previous.get index) = some value at found
    split at found
    · cases Option.some.inj found
      simp only [NatBindings.set.sizeOf_spec]
      omega
    · have hLt := ih found
      simp only [NatBindings.set.sizeOf_spec]
      omega

/-- An exact member's upper bound retrieved from `NatBindings CompilerTyp` is strictly smaller than the map. -/
private theorem bindingsMemberUpperSizeOf {entries index m' lower upper cap}
    (found : (entries : NatBindings CompilerTyp) index = some ⟨m', .TOnlyMember lower upper, cap⟩) :
    sizeOf (⟨m', upper, cap⟩ : CompilerTyp) < sizeOf entries := by
  have hLt := bindingsGetSizeOf found
  have hSub : sizeOf (⟨m', upper, cap⟩ : CompilerTyp) < sizeOf (⟨m', .TOnlyMember lower upper, cap⟩ : CompilerTyp) := by
    simp only [Closure.mk.sizeOf_spec]
    have hAst : sizeOf upper < sizeOf (Pre.AST.TOnlyMember lower upper) := by simp; omega
    omega
  exact Nat.lt_trans hSub hLt

/-- Whether a compiled type is syntactically non-bottom after unfolding captured exact-member aliases. -/
private def nonBot (self : CompilerTyp) : Bool :=
  match self with
  | ⟨m, value, captured⟩ =>
    match value with
    | .TBot => false
    | .TAnd left right => nonBot ⟨m, left, captured⟩ && nonBot ⟨m, right, captured⟩
    | .TOr left right => nonBot ⟨m, left, captured⟩ || nonBot ⟨m, right, captured⟩
    | .TOnlySelection (.val (.onlyTypeDef body)) => nonBot ⟨m, body, captured⟩
    | .TOnlySelection (.ref _ under) =>
      match _hCap : captured under.sourceIndex.down with
      | some ⟨m', .TOnlyMember _ upper, cap⟩ => nonBot ⟨m', upper, cap⟩
      | _ => true
    | _ => true
termination_by sizeOf self
decreasing_by
  all_goals
    first
    | (simp_wf; omega)
    | (have hLt := bindingsMemberUpperSizeOf _hCap; simp only [Closure.mk.sizeOf_spec, sizeOf_nat] at hLt; simp_wf; omega)

mutual

/-- Structural invariant preserved from `noBottom`: non-bottom types carry no reachable bottom upper bounds,
and when `nested = true` no reachable bottom lower bounds either. -/
private def safe (nested : Bool) (self : CompilerTyp) : Prop :=
  match self with
  | ⟨m, value, captured⟩ =>
    (match value with
      | .TBot => nested = false
      | .TAnd left right => safe nested ⟨m, left, captured⟩ ∧ safe nested ⟨m, right, captured⟩
      | .TOr left right =>
        if nested then
          (nonBot ⟨m, left, captured⟩ = true ∨ nonBot ⟨m, right, captured⟩ = true) ∧
            (nonBot ⟨m, left, captured⟩ = true → safe true ⟨m, left, captured⟩) ∧
            (nonBot ⟨m, right, captured⟩ = true → safe true ⟨m, right, captured⟩) ∧
            safe false ⟨m, left, captured⟩ ∧ safe false ⟨m, right, captured⟩
        else
          safe false ⟨m, left, captured⟩ ∧ safe false ⟨m, right, captured⟩
      | .TOnlyMember lower upper =>
        (if nested then safe true ⟨m, lower, captured⟩
          else (nonBot ⟨m, lower, captured⟩ = true → safe true ⟨m, lower, captured⟩) ∧
            safe false ⟨m, lower, captured⟩) ∧
        safe true ⟨m, upper, captured⟩
      | .TOnlySelection (.val (.onlyTypeDef body)) => safe true ⟨m, body, captured⟩
      | .TOnlySelection (.ref _ under) =>
        match _hCap : captured under.sourceIndex.down with
        | some ⟨m', .TOnlyMember _ upper, cap⟩ => safe nested ⟨m', upper, cap⟩
        | _ => True
      | _ => True) ∧
    safeCaps captured
termination_by (sizeOf self, 0)
decreasing_by
  all_goals
    first
    | (simp_wf; omega)
    | (have hLt := bindingsMemberUpperSizeOf _hCap; simp only [Closure.mk.sizeOf_spec, sizeOf_nat] at hLt; simp_wf; omega)

/-- Every captured binding in `entries` is either `noBottom`-safe or an exact-member wrapper of a `safe false` type. -/
private def safeCapEntry (cap : CompilerTyp) : Prop :=
  (safe false cap ∧ nonBot cap = true) ∨
    match cap with
    | ⟨m', .TOnlyMember lower upper, c⟩ => lower = upper ∧ safe false ⟨m', upper, c⟩
    | _ => False
termination_by (sizeOf cap, 1)
decreasing_by
  all_goals simp_wf; omega

/-- Structural invariant on a captured-binding map. -/
private def safeCaps (entries : NatBindings CompilerTyp) : Prop :=
  match entries with
  | .empty => True
  | .set previous _ cap => safeCapEntry cap ∧ safeCaps previous
termination_by (sizeOf entries, 2)
decreasing_by
  all_goals simp_wf; omega

end

/-- Lookup in a `safeCaps`-validated map recovers the entry's capture invariant. -/
private theorem safeCapsGet {entries index cap}
    (all : safeCaps entries) (found : entries index = some cap) : safeCapEntry cap := by
  induction entries with
  | empty => cases found
  | set previous key entry ih =>
    rw [safeCaps] at all
    change (if key = index then some entry else previous.get index) = some cap at found
    split at found
    · cases Option.some.inj found
      exact all.1
    · exact ih all.2 found

/-- Every stored entry in `entries` satisfies `safe false` and `nonBot = true`. -/
private def safeEntries (entries : NatBindings CompilerTyp) : Prop :=
  match entries with
  | .empty => True
  | .set previous _ entry => (safe false entry ∧ nonBot entry = true) ∧ safeEntries previous

/-- Lookup in a `safeEntries`-validated map yields a safe, non-bottom entry. -/
private theorem safeEntriesGet {entries index entry}
    (all : safeEntries entries) (found : entries index = some entry) : safe false entry ∧ nonBot entry = true := by
  induction entries with
  | empty => cases found
  | set previous key value ih =>
    change (if key = index then some value else previous.get index) = some entry at found
    split at found
    · cases Option.some.inj found
      exact all.1
    · exact ih all.2 found

/-- Removing a key preserves `safeEntries`. -/
private theorem safeEntriesWithout {entries}
    (all : safeEntries entries) (target : Nat) : safeEntries (CompilerTyp.without entries target) := by
  induction entries with
  | empty => trivial
  | set previous index entry ih =>
    unfold CompilerTyp.without
    dsimp only
    split
    · exact ih all.2
    · exact ⟨all.1, ih all.2⟩

/-- Every `safe true` type is non-bottom. -/
private theorem safeTrueNonBot (self : CompilerTyp) (ok : safe true self) : nonBot self = true := by
  match self with
  | ⟨m, .TBot, captured⟩ => rw [safe] at ok; cases ok.1
  | ⟨m, .TAnd left right, captured⟩ =>
    rw [safe] at ok
    rw [nonBot, Bool.and_eq_true]
    exact ⟨safeTrueNonBot ⟨m, left, captured⟩ ok.1.1, safeTrueNonBot ⟨m, right, captured⟩ ok.1.2⟩
  | ⟨m, .TOr left right, captured⟩ =>
    rw [safe] at ok
    rw [nonBot, Bool.or_eq_true]
    exact ok.1.1
  | ⟨m, .TOnlySelection (.val (.onlyTypeDef body)), captured⟩ =>
    rw [safe] at ok
    rw [nonBot]
    exact safeTrueNonBot ⟨m, body, captured⟩ ok.1
  | ⟨m, .TOnlySelection (.ref carrier under), captured⟩ =>
    rw [safe] at ok
    rw [nonBot]
    have hOk := ok.1
    split at hOk
    · next m' lower upper capC hCap =>
      have hLt := bindingsMemberUpperSizeOf hCap
      exact safeTrueNonBot ⟨m', upper, capC⟩ hOk
    · next hNe =>
      cases hCap : captured under.sourceIndex.down with
      | none => rfl
      | some cap =>
        rcases cap with ⟨m', cVal, capC⟩
        cases cVal with
        | TOnlyMember l' u' => exact (hNe m' l' u' capC hCap).elim
        | _ => rfl
  | ⟨m, .TTop, captured⟩
  | ⟨m, .TLit, captured⟩
  | ⟨m, .TFn _ _, captured⟩
  | ⟨m, .TOnlyMember _ _, captured⟩
  | ⟨m, .TOnlySelection (.val (.lit _)), captured⟩
  | ⟨m, .TOnlySelection (.val (.fn _ _)), captured⟩
  | ⟨m, .TOnlySelection (.val (.fnPrimitive _ _)), captured⟩ => simp [nonBot]
termination_by sizeOf self
decreasing_by
  all_goals
    try simp only [Closure.mk.sizeOf_spec, sizeOf_nat] at hLt
    simp_wf; omega

/-- `safe true` implies `safe false`. -/
private theorem safeTrueFalse (self : CompilerTyp) (ok : safe true self) : safe false self := by
  match self with
  | ⟨m, .TBot, captured⟩ => rw [safe] at ok; cases ok.1
  | ⟨m, .TAnd left right, captured⟩ =>
    rw [safe] at ok ⊢
    exact ⟨⟨safeTrueFalse ⟨m, left, captured⟩ ok.1.1, safeTrueFalse ⟨m, right, captured⟩ ok.1.2⟩, ok.2⟩
  | ⟨m, .TOr left right, captured⟩ =>
    rw [safe] at ok ⊢
    exact ⟨⟨ok.1.2.2.2.1, ok.1.2.2.2.2⟩, ok.2⟩
  | ⟨m, .TOnlyMember lower upper, captured⟩ =>
    rw [safe] at ok ⊢
    exact ⟨⟨⟨λ _ => ok.1.1, safeTrueFalse ⟨m, lower, captured⟩ ok.1.1⟩, ok.1.2⟩, ok.2⟩
  | ⟨m, .TOnlySelection (.val (.onlyTypeDef body)), captured⟩ =>
    rw [safe] at ok ⊢; exact ok
  | ⟨m, .TOnlySelection (.ref carrier under), captured⟩ =>
    rw [safe] at ok ⊢
    refine ⟨?_, ok.2⟩
    have hOk := ok.1
    split at hOk
    · next m' lower upper capC hCap =>
      have hLt := bindingsMemberUpperSizeOf hCap
      exact safeTrueFalse ⟨m', upper, capC⟩ hOk
    · next hNe =>
      cases hCap : captured under.sourceIndex.down with
      | none => trivial
      | some cap =>
        rcases cap with ⟨m', cVal, capC⟩
        cases cVal with
        | TOnlyMember l' u' => exact (hNe m' l' u' capC hCap).elim
        | _ => trivial
  | ⟨m, .TTop, captured⟩
  | ⟨m, .TLit, captured⟩
  | ⟨m, .TFn _ _, captured⟩
  | ⟨m, .TOnlySelection (.val (.lit _)), captured⟩
  | ⟨m, .TOnlySelection (.val (.fn _ _)), captured⟩
  | ⟨m, .TOnlySelection (.val (.fnPrimitive _ _)), captured⟩ =>
    simp only [safe] at ok ⊢; exact ⟨trivial, ok.2⟩
termination_by sizeOf self
decreasing_by
  all_goals
    try simp only [Closure.mk.sizeOf_spec, sizeOf_nat] at hLt
    simp_wf; omega

/-- `noBottom.visit` combined with safe captures establishes `safe` and `nonBot`. -/
private theorem noBottomVisitSafe {captured}
    (capsOk : safeEntries captured)
    (capsSafe : safeCaps captured)
    (value : Typ m) (nested : Bool) (ok : CompilerTyp.noBottom.visit value nested = true) :
    safe nested ⟨m, value, captured⟩ ∧ nonBot ⟨m, value, captured⟩ = true := by
  cases value with
  | TBot => unfold CompilerTyp.noBottom.visit at ok; cases ok
  | TAnd left right =>
    unfold CompilerTyp.noBottom.visit at ok
    rw [Bool.and_eq_true] at ok
    have hL := noBottomVisitSafe capsOk capsSafe left nested ok.1
    have hR := noBottomVisitSafe capsOk capsSafe right nested ok.2
    rw [safe, nonBot]
    exact ⟨⟨⟨hL.1, hR.1⟩, capsSafe⟩, by rw [Bool.and_eq_true]; exact ⟨hL.2, hR.2⟩⟩
  | TOr left right =>
    unfold CompilerTyp.noBottom.visit at ok
    rw [Bool.and_eq_true] at ok
    have hL := noBottomVisitSafe capsOk capsSafe left nested ok.1
    have hR := noBottomVisitSafe capsOk capsSafe right nested ok.2
    rw [safe, nonBot]
    refine ⟨⟨?_, capsSafe⟩, by rw [Bool.or_eq_true]; exact .inl hL.2⟩
    cases nested with
    | false => exact ⟨hL.1, hR.1⟩
    | true => exact ⟨.inl hL.2, λ _ => hL.1, λ _ => hR.1, safeTrueFalse _ hL.1, safeTrueFalse _ hR.1⟩
  | TOnlyMember lower upper =>
    unfold CompilerTyp.noBottom.visit at ok
    rw [Bool.and_eq_true] at ok
    have hU := noBottomVisitSafe capsOk capsSafe upper true ok.2
    rw [safe]
    refine ⟨⟨⟨?_, hU.1⟩, capsSafe⟩, by simp [nonBot]⟩
    cases lower with
    | TBot =>
      cases nested with
      | true => dsimp only at ok; cases ok.1
      | false =>
        refine ⟨λ hBot => ?_, ?_⟩
        · simp [nonBot] at hBot
        · rw [safe]; exact ⟨rfl, capsSafe⟩
    | _ =>
      have hL := noBottomVisitSafe capsOk capsSafe _ true ok.1
      cases nested with
      | true => exact hL.1
      | false => exact ⟨λ _ => hL.1, safeTrueFalse _ hL.1⟩
  | TOnlySelection pure =>
    cases pure with
    | val val =>
      cases val with
      | onlyTypeDef body =>
        unfold CompilerTyp.noBottom.visit at ok
        have hB := noBottomVisitSafe capsOk capsSafe body true ok
        rw [safe, nonBot]
        exact ⟨⟨hB.1, capsSafe⟩, hB.2⟩
      | _ =>
        refine ⟨by simp only [safe]; exact ⟨trivial, capsSafe⟩, by simp [nonBot]⟩
    | ref _ under =>
      rw [safe, nonBot]
      refine ⟨⟨?_, capsSafe⟩, ?_⟩
      · split
        · next m' lower upper capC hCap =>
          have hCapOk := safeEntriesGet capsOk hCap
          rw [safe] at hCapOk
          cases nested with
          | true => exact hCapOk.1.1.2
          | false => exact safeTrueFalse _ hCapOk.1.1.2
        · trivial
      · split
        · next m' lower upper capC hCap =>
          have hCapOk := safeEntriesGet capsOk hCap
          rw [safe] at hCapOk
          exact safeTrueNonBot _ hCapOk.1.1.2
        · rfl
  | _ =>
    refine ⟨by simp only [safe]; exact ⟨trivial, capsSafe⟩, by simp [nonBot]⟩

/-- `noBottom` guarantees both `safe false` and `nonBot = true`. -/
private theorem noBottomSafe {self budget}
    (ok : CompilerTyp.noBottom self budget = true) : safe false self ∧ nonBot self = true := by
  induction budget generalizing self with
  | zero => unfold CompilerTyp.noBottom at ok; cases ok
  | succ k ih =>
    rcases self with ⟨m, value, captured⟩
    unfold CompilerTyp.noBottom at ok
    rw [Bool.and_eq_true] at ok
    have hCaps (entries : NatBindings CompilerTyp)
        (hB : CompilerTyp.noBottomBounds entries (λ typ => CompilerTyp.noBottom typ k) = true) :
        safeEntries entries ∧ safeCaps entries := by
      induction entries with
      | empty => exact ⟨trivial, by rw [safeCaps]; trivial⟩
      | set previous index entry ihB =>
        unfold CompilerTyp.noBottomBounds at hB
        rw [Bool.and_eq_true] at hB
        have hEntry := ih hB.1
        have hPrev := ihB hB.2
        exact ⟨⟨hEntry, hPrev.1⟩, by rw [safeCaps]; exact ⟨by unfold safeCapEntry; exact .inl hEntry, hPrev.2⟩⟩
    have hC := hCaps captured ok.2
    exact noBottomVisitSafe hC.1 hC.2 value false ok.1

/-- `noBottomBounds` yields `safeEntries`. -/
private theorem noBottomBoundsSafe {entries budget}
    (ok : CompilerTyp.noBottomBounds entries (λ typ => CompilerTyp.noBottom typ budget) = true) :
    safeEntries entries := by
  induction entries with
  | empty => trivial
  | set previous index entry ih =>
    unfold CompilerTyp.noBottomBounds at ok
    rw [Bool.and_eq_true] at ok
    exact ⟨noBottomSafe ok.1, ih ok.2⟩

/-- `nonBot` commutes with `mergeTypes` as Boolean conjunction/disjunction. -/
private theorem nonBotMergeTypes (union : Bool) (left right : CompilerTyp) :
    nonBot (CompilerTyp.mergeTypes union left right) =
      if union then nonBot left || nonBot right else nonBot left && nonBot right := by
  rcases left with ⟨lm, lval, lcap⟩
  rcases right with ⟨rm, rval, rcap⟩
  cases union with
  | false =>
    change nonBot ⟨1, .TAnd (.TOnlySelection (.ref (P' := { B := String, I := .Serial, index := ⟨0⟩ }) .only (.lower .same)))
      (.TOnlySelection (.ref IndexEncoding.SerialProxy.only .same)), _⟩ = _
    rw [nonBot]; rw [nonBot, nonBot]; rfl
  | true =>
    change nonBot ⟨1, .TOr (.TOnlySelection (.ref (P' := { B := String, I := .Serial, index := ⟨0⟩ }) .only (.lower .same)))
      (.TOnlySelection (.ref IndexEncoding.SerialProxy.only .same)), _⟩ = _
    rw [nonBot]; rw [nonBot, nonBot]; rfl

/-- `mergeTypes` preserves `safe false`, and preserves `safe true` under matching branch guarantees. -/
private theorem safeMergeTypes {union left right}
    (leftSafe : safe false left) (rightSafe : safe false right) :
    safe false (CompilerTyp.mergeTypes union left right) ∧
      (∀ (_and : union = false) (_left : safe true left) (_right : safe true right),
        safe true (CompilerTyp.mergeTypes false left right)) ∧
      (∀ (_or : union = true) (_nonBot : nonBot left = true ∨ nonBot right = true)
        (_left : ∀ (_ok : nonBot left = true), safe true left)
        (_right : ∀ (_ok : nonBot right = true), safe true right),
        safe true (CompilerTyp.mergeTypes true left right)) := by
  rcases left with ⟨lm, lval, lcap⟩
  rcases right with ⟨rm, rval, rcap⟩
  let capMap := (NatBindings.empty.set 0 (CompilerTyp.exactMember ⟨lm, lval, lcap⟩)).set 1
    (CompilerTyp.exactMember ⟨rm, rval, rcap⟩)
  have hCaps : safeCaps capMap := by
    dsimp only [capMap, CompilerTyp.exactMember]
    rw [safeCaps, safeCaps, safeCaps, safeCapEntry, safeCapEntry]
    exact ⟨.inr ⟨rfl, rightSafe⟩, .inr ⟨rfl, leftSafe⟩, trivial⟩
  have hSel0 (nested : Bool) (hL : safe nested ⟨lm, lval, lcap⟩) :
      safe nested ⟨1, .TOnlySelection (.ref (P' := { B := String, I := .Serial, index := ⟨0⟩ }) .only (.lower .same)), capMap⟩ := by
    rw [safe]
    exact ⟨hL, hCaps⟩
  have hSel1 (nested : Bool) (hR : safe nested ⟨rm, rval, rcap⟩) :
      safe nested ⟨1, .TOnlySelection (.ref IndexEncoding.SerialProxy.only .same), capMap⟩ := by
    rw [safe]
    exact ⟨hR, hCaps⟩
  have hEqF : CompilerTyp.mergeTypes false ⟨lm, lval, lcap⟩ ⟨rm, rval, rcap⟩ =
      ⟨1, .TAnd (.TOnlySelection (.ref (P' := { B := String, I := .Serial, index := ⟨0⟩ }) .only (.lower .same)))
        (.TOnlySelection (.ref IndexEncoding.SerialProxy.only .same)), capMap⟩ := rfl
  have hEqT : CompilerTyp.mergeTypes true ⟨lm, lval, lcap⟩ ⟨rm, rval, rcap⟩ =
      ⟨1, .TOr (.TOnlySelection (.ref (P' := { B := String, I := .Serial, index := ⟨0⟩ }) .only (.lower .same)))
        (.TOnlySelection (.ref IndexEncoding.SerialProxy.only .same)), capMap⟩ := rfl
  refine ⟨?_, ?_, ?_⟩
  · cases union with
    | false => rw [hEqF, safe]; exact ⟨⟨hSel0 false leftSafe, hSel1 false rightSafe⟩, hCaps⟩
    | true => rw [hEqT, safe]; exact ⟨⟨hSel0 false leftSafe, hSel1 false rightSafe⟩, hCaps⟩
  · intro _ hL hR
    rw [hEqF, safe]
    exact ⟨⟨hSel0 true hL, hSel1 true hR⟩, hCaps⟩
  · intro _ hOr hL hR
    rw [hEqT, safe]
    have hNonL : nonBot ⟨1, .TOnlySelection (.ref (P' := { B := String, I := .Serial, index := ⟨0⟩ }) .only (.lower .same)), capMap⟩ =
        nonBot ⟨lm, lval, lcap⟩ := by rw [nonBot]; rfl
    have hNonR : nonBot ⟨1, .TOnlySelection (.ref IndexEncoding.SerialProxy.only .same), capMap⟩ =
        nonBot ⟨rm, rval, rcap⟩ := by rw [nonBot]; rfl
    refine ⟨⟨?_, ?_, ?_, hSel0 false leftSafe, hSel1 false rightSafe⟩, hCaps⟩
    · rw [hNonL, hNonR]; exact hOr
    · intro h; rw [hNonL] at h; exact hSel0 true (hL h)
    · intro h; rw [hNonR] at h; exact hSel1 true (hR h)

/-- Reading an exact member without contextual bounds yields its declared interval directly. -/
private theorem memberBoundsExactEmpty {val c context budget res}
    (found : CompilerTyp.memberBounds ⟨m, .TOnlyMember val val, c⟩ context .empty budget = .yield res) :
    res = some (⟨m, val, c⟩, ⟨m, val, c⟩) := by
  cases budget with
  | zero => unfold CompilerTyp.memberBounds CompilerTyp.project at found; cases found
  | succ budget =>
    unfold CompilerTyp.memberBounds CompilerTyp.project CompilerTyp.viaBounds at found
    exact (Rec.Outcome.yield.inj found).symm

/-- Safe-interval postcondition for `memberBounds` under safe contexts. -/
private def goodInterval (nested : Bool) (self : CompilerTyp) (iv : CompilerTyp.MemberInterval) : Prop :=
  if nested then safe true iv.1 ∧ safe true iv.2
  else if nonBot self then (∀ (_ok : nonBot iv.1 = true), safe true iv.1) ∧ safe false iv.1 ∧ safe true iv.2
  else CompilerTyp.isBottomInterval iv = true ∧ safe false iv.1

/-- No-bottom invariant for `CompilerTyp.memberBounds` at fuel budget `budget`. -/
private abbrev memberBoundsNoBotAt (budget : Nat) : Prop :=
  ∀ {self context bounds nested} (_ctx : safeEntries context) (_bnd : safeEntries bounds)
    (_safe : safe nested self),
    (∀ {iv} (_found : CompilerTyp.memberBounds self context bounds budget = .yield (some iv)),
      goodInterval nested self iv) ∧
    (∀ (_bot : nonBot self = false), CompilerTyp.memberBounds self context bounds budget ≠ .yield none)

/-- No-bottom invariant for `CompilerTyp.splitLattice` at fuel budget `budget`. -/
private abbrev splitLatticeNoBotAt (budget : Nat) : Prop :=
  ∀ {self context bounds union check} (_ctx : safeEntries context) (_bnd : safeEntries bounds)
    (_safe : safe false self) (_nb : nonBot self = union)
    (_check : ∀ {left right} (_left : safe false left) (_right : safe false right)
      (_either : nonBot left = union ∨ nonBot right = union), check left right ≠ .yield ⟨true⟩),
    CompilerTyp.splitLattice self context bounds union check budget ≠ .yield ⟨true⟩

/-- No-bottom invariant for `CompilerTyp.subtypeWith` at fuel budget `budget`. -/
private abbrev subtypeWithNoBotAt (budget : Nat) : Prop :=
  ∀ {left right context scope bounds} (_ctx : safeEntries context) (_bnd : safeEntries bounds)
    (_leftSafe : safe false left) (_leftNb : nonBot left = true)
    (_rightSafe : right.value = .TBot ∨ safe false right) (_rightNb : nonBot right = false),
    CompilerTyp.subtypeWith left right context scope bounds budget ≠ .yield ⟨true⟩

/-- No-bottom invariant for `CompilerTyp.viaBounds.emit` at fuel budget `budget`. -/
private abbrev emitNoBotAt (budget : Nat) : Prop :=
  ∀ {T : Type 2} {context remaining empty merge use declared lower upper}
    (P : (outcome : Rec.Outcome T) → Prop) (_ctx : safeEntries context) (_rem : safeEntries remaining)
    (_out : P .outOfFuel) (_emp : P (.yield empty))
    (_merge : ∀ {first} {rest : Unit → Rec.Outcome T} (_first : P first) (_rest : P (rest ())), P (merge first rest))
    (_use : ∀ {l u} (_loT : ∀ (_ok : nonBot l = true), safe true l) (_loF : safe false l) (_hiT : safe true u),
      P (use l u remaining))
    (_loT : ∀ (_ok : nonBot lower = true), safe true lower) (_loF : safe false lower) (_hiT : safe true upper),
    P (CompilerTyp.viaBounds.emit context empty merge use declared remaining lower upper budget)

/-- No-bottom invariant for `CompilerTyp.viaBounds` at fuel budget `budget`. -/
private abbrev viaBoundsNoBotAt (budget : Nat) : Prop :=
  ∀ {T : Type 2} {context bounds empty merge use declared candidates}
    (P : (outcome : Rec.Outcome T) → Prop) (_ctx : safeEntries context) (_bnd : safeEntries bounds)
    (_cand : safeEntries candidates) (_out : P .outOfFuel) (_emp : P (.yield empty))
    (_merge : ∀ {first} {rest : Unit → Rec.Outcome T} (_first : P first) (_rest : P (rest ())), P (merge first rest))
    (_use : ∀ {l u rem} (_rem : safeEntries rem) (_loT : ∀ (_ok : nonBot l = true), safe true l)
      (_loF : safe false l) (_hiT : safe true u), P (use l u rem)),
    P (CompilerTyp.viaBounds context bounds empty merge use budget declared candidates)

/-- Bundled soundness invariants proving `subtypeWith` cannot reach bottom from `noBottom` inputs. -/
private structure noBotSoundAt (budget : Nat) : Prop where
  memberBounds : memberBoundsNoBotAt budget
  splitLattice : splitLatticeNoBotAt budget
  subtypeWith : subtypeWithNoBotAt budget
  emit : emitNoBotAt budget
  viaBounds : viaBoundsNoBotAt budget

/-- `noBottom` inputs can never satisfy `subtypeWith` into a bottom target. -/
private theorem noBotSound (budget : Nat) : noBotSoundAt budget := by
  have viaFrom {k} (mb : memberBoundsNoBotAt k) (em : emitNoBotAt k) : viaBoundsNoBotAt k := by
    intro T context bounds empty merge use declared candidates P hCtx hBnd hCand hOut hEmp hMerge hUse
    induction candidates with
    | empty =>
      unfold CompilerTyp.viaBounds
      exact hEmp
    | set previous index entry ih =>
      unfold CompilerTyp.viaBounds
      dsimp only
      apply hMerge _ (ih hCand.2)
      have hRem := safeEntriesWithout hBnd index
      have hAvail : safeEntries (if declared then .empty else CompilerTyp.without bounds index) := by
        cases declared <;> first | trivial | exact hRem
      have hTyp : safe false ((context index).getD entry) ∧ nonBot ((context index).getD entry) = true := by
        cases hGet : context index with
        | none => exact hCand.1
        | some found => exact safeEntriesGet hCtx hGet
      unfold withResult
      cases hMb : CompilerTyp.memberBounds ((context index).getD entry) context _ k with
      | outOfFuel => exact hOut
      | yield res =>
        cases res with
        | none => exact hEmp
        | some iv =>
          have hGood := (mb hCtx hAvail hTyp.1).1 hMb
          unfold goodInterval at hGood
          simp only [hTyp.2, ↓reduceIte] at hGood
          exact em P hCtx hRem hOut hEmp hMerge (λ h1 h2 h3 => hUse hRem h1 h2 h3) hGood.1 hGood.2.1 hGood.2.2
  have combineNotTrue {first : Rec.Outcome CompilerTyp.Subtyping} {rest : Unit → Rec.Outcome CompilerTyp.Subtyping}
      (hFirst : first ≠ .yield ⟨true⟩) (hRest : rest () ≠ .yield ⟨true⟩) :
      CompilerTyp.combine ⟨true⟩ first rest ≠ .yield ⟨true⟩ := by
    unfold CompilerTyp.combine
    cases first with
    | outOfFuel =>
      cases hR : rest () with
      | outOfFuel => intro h; cases h
      | yield v =>
        cases v with
        | up b =>
          cases b with
          | true => exact (hRest hR).elim
          | false => intro h; cases h
    | yield v =>
      cases v with
      | up b =>
        cases b with
        | true => exact (hFirst rfl).elim
        | false => exact hRest
  have combineNotTrueFalse {first : Rec.Outcome CompilerTyp.Subtyping} {rest : Unit → Rec.Outcome CompilerTyp.Subtyping}
      (hEither : first ≠ .yield ⟨true⟩ ∨ rest () ≠ .yield ⟨true⟩) :
      CompilerTyp.combine ⟨false⟩ first rest ≠ .yield ⟨true⟩ := by
    unfold CompilerTyp.combine
    cases first with
    | outOfFuel =>
      cases hR : rest () with
      | outOfFuel => intro h; cases h
      | yield v =>
        cases v with
        | up b => cases b <;> (intro h; cases h)
    | yield v =>
      cases v with
      | up b =>
        cases b with
        | false => intro h; cases h
        | true =>
          rcases hEither with hF | hR
          · exact (hF rfl).elim
          · exact hR
  refine Nat.strongRecOn budget (λ budget ihAll => ?_)
  cases budget with
  | zero =>
    have mb0 : memberBoundsNoBotAt 0 := by
      intro _ _ _ _ _ _ _
      exact ⟨λ {_} h => (by unfold CompilerTyp.memberBounds CompilerTyp.project at h; cases h),
        λ _ h => (by unfold CompilerTyp.memberBounds CompilerTyp.project at h; cases h)⟩
    have em0 : emitNoBotAt 0 := by
      intro _ _ _ _ _ _ _ _ _ _ _ _ hOut _ _ _ _ _ _
      unfold CompilerTyp.viaBounds.emit
      exact hOut
    refine ⟨mb0, ?_, ?_, em0, viaFrom mb0 em0⟩
    · intro _ _ _ _ _ _ _ _ _ _ h; unfold CompilerTyp.splitLattice at h; cases h
    · intro _ _ _ _ _ _ _ _ _ _ _ h; unfold CompilerTyp.subtypeWith at h; cases h
  | succ k =>
    have ih : noBotSoundAt k := ihAll k (Nat.lt_succ_self k)
    have notBotIv {iv : CompilerTyp.MemberInterval} (hHi : safe true iv.2) : CompilerTyp.isBottomInterval iv = false := by
      rcases iv with ⟨⟨_, lVal, _⟩, ⟨_, uVal, _⟩⟩
      unfold CompilerTyp.isBottomInterval
      cases lVal <;> cases uVal <;> try rfl
      have hNb := safeTrueNonBot _ hHi
      unfold nonBot at hNb
      cases hNb
    let mergeIv (u : Bool) (left right : CompilerTyp.MemberInterval) :=
      if CompilerTyp.isBottomInterval left then (if u then right else left)
      else if CompilerTyp.isBottomInterval right then (if u then left else right)
      else (CompilerTyp.mergeTypes (!u) left.1 right.1, CompilerTyp.mergeTypes u left.2 right.2)
    have hMergeIv (union : Bool) {iv₁ iv₂ : CompilerTyp.MemberInterval} :
        ((safe true iv₁.1 ∧ safe true iv₁.2) → (safe true iv₂.1 ∧ safe true iv₂.2) →
          safe true (mergeIv union iv₁ iv₂).1 ∧ safe true (mergeIv union iv₁ iv₂).2) ∧
        (((nonBot iv₁.1 = true → safe true iv₁.1) ∧ safe false iv₁.1 ∧ safe true iv₁.2) →
          ((nonBot iv₂.1 = true → safe true iv₂.1) ∧ safe false iv₂.1 ∧ safe true iv₂.2) →
          (nonBot (mergeIv union iv₁ iv₂).1 = true → safe true (mergeIv union iv₁ iv₂).1) ∧
            safe false (mergeIv union iv₁ iv₂).1 ∧ safe true (mergeIv union iv₁ iv₂).2) := by
      refine ⟨λ h1 h2 => ?_, λ h1 h2 => ?_⟩
      · dsimp only [mergeIv]
        rw [notBotIv h1.2, notBotIv h2.2]
        cases union with
        | false =>
          have hLo := safeMergeTypes (union := true) (safeTrueFalse _ h1.1) (safeTrueFalse _ h2.1)
          have hHi := safeMergeTypes (union := false) (safeTrueFalse _ h1.2) (safeTrueFalse _ h2.2)
          exact ⟨hLo.2.2 rfl (.inl (safeTrueNonBot _ h1.1)) (λ _ => h1.1) (λ _ => h2.1), hHi.2.1 rfl h1.2 h2.2⟩
        | true =>
          have hLo := safeMergeTypes (union := false) (safeTrueFalse _ h1.1) (safeTrueFalse _ h2.1)
          have hHi := safeMergeTypes (union := true) (safeTrueFalse _ h1.2) (safeTrueFalse _ h2.2)
          exact ⟨hLo.2.1 rfl h1.1 h2.1, hHi.2.2 rfl (.inl (safeTrueNonBot _ h1.2)) (λ _ => h1.2) (λ _ => h2.2)⟩
      · dsimp only [mergeIv]
        rw [notBotIv h1.2.2, notBotIv h2.2.2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases union with
        | false =>
          have hLo := safeMergeTypes (union := true) h1.2.1 h2.2.1
          have hHi := safeMergeTypes (union := false) (safeTrueFalse _ h1.2.2) (safeTrueFalse _ h2.2.2)
          refine ⟨λ hNb => ?_, hLo.1, hHi.2.1 rfl h1.2.2 h2.2.2⟩
          simp only [Bool.not_false, nonBotMergeTypes, ↓reduceIte, Bool.or_eq_true] at hNb
          exact hLo.2.2 rfl hNb h1.1 h2.1
        | true =>
          have hLo := safeMergeTypes (union := false) h1.2.1 h2.2.1
          have hHi := safeMergeTypes (union := true) (safeTrueFalse _ h1.2.2) (safeTrueFalse _ h2.2.2)
          refine ⟨λ hNb => ?_, hLo.1, hHi.2.2 rfl (.inl (safeTrueNonBot _ h1.2.2)) (λ _ => h1.2.2) (λ _ => h2.2.2)⟩
          simp only [Bool.not_true, nonBotMergeTypes, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hNb
          exact hLo.2.1 rfl (h1.1 hNb.1) (h2.1 hNb.2)
    have hSelBound {T : Type 2} {m' : Nat} {value : Pure m'} {captured context bounds : NatBindings CompilerTyp}
        {absent : T} {use : (iv : CompilerTyp.MemberInterval) → Rec.Outcome T}
        {alternatives : Option ((first : Rec.Outcome T) → (rest : Unit → Rec.Outcome T) → Rec.Outcome T)}
        (P : (outcome : Rec.Outcome T) → Prop)
        (hCtx : safeEntries context)
        (hBnd : safeEntries bounds)
        (hSelfSafe : safe false ⟨m', .TOnlySelection value, captured⟩)
        (hOut : P .outOfFuel) (hAbs : nonBot ⟨m', .TOnlySelection value, captured⟩ = true → P (.yield absent))
        (hAlt : ∀ {merge}, alternatives = some merge → ∀ {a b}, P a → P (b ()) → P (merge a b))
        (hUseTrue : ∀ {iv}, nonBot ⟨m', .TOnlySelection value, captured⟩ = true →
          safe false iv.2 → nonBot iv.2 = true → (safe true ⟨m', .TOnlySelection value, captured⟩ → safe true iv.2) →
          P (use iv))
        (hUseFalse : ∀ {iv}, nonBot ⟨m', .TOnlySelection value, captured⟩ = false →
          safe false iv.1 → nonBot iv.1 = false → safe false iv.2 → nonBot iv.2 = false →
          P (use iv)) :
        P (CompilerTyp.withSelection value captured context bounds absent use k alternatives) := by
      cases hK : k with
      | zero => unfold CompilerTyp.withSelection; exact hOut
      | succ k' =>
        have ih' : noBotSoundAt k' := ihAll k' (by omega)
        unfold CompilerTyp.withSelection
        dsimp only
        have hReadSafe {owner : CompilerTyp} {cands : NatBindings CompilerTyp}
            (hCands : safeEntries cands)
            (hOwnerS : safe false owner) (hOwnerNb : nonBot owner = true)
            (hSelNb : nonBot ⟨m', .TOnlySelection value, captured⟩ = true) :
            P (withResult (CompilerTyp.memberBounds owner context cands k') absent use) := by
          unfold withResult
          cases hMb : CompilerTyp.memberBounds owner context cands k' with
          | outOfFuel => exact hOut
          | yield res =>
            cases res with
            | none => exact hAbs hSelNb
            | some iv =>
              have hGood := (ih'.memberBounds hCtx hCands hOwnerS).1 hMb
              unfold goodInterval at hGood; simp only [hOwnerNb, ↓reduceIte] at hGood
              exact hUseTrue hSelNb (safeTrueFalse _ hGood.2.2) (safeTrueNonBot _ hGood.2.2) (λ _ => hGood.2.2)
        have hInheritSafe {owner : CompilerTyp}
            (hOwnerS : safe false owner) (hOwnerNb : nonBot owner = true)
            (hSelNb : nonBot ⟨m', .TOnlySelection value, captured⟩ = true) :
            P (match (generalizing := false) bounds, alternatives with
              | .set _ _ _, some merge =>
                merge (withResult (CompilerTyp.memberBounds owner context .empty k') absent use)
                  (λ _ => withResult (CompilerTyp.memberBounds owner context bounds k') absent use)
              | _, _ => withResult (CompilerTyp.memberBounds owner context bounds k') absent use) := by
          cases bounds with
          | empty => exact hReadSafe trivial hOwnerS hOwnerNb hSelNb
          | set _ _ _ =>
            cases alternatives with
            | none => exact hReadSafe hBnd hOwnerS hOwnerNb hSelNb
            | some merge => exact hAlt rfl (hReadSafe trivial hOwnerS hOwnerNb hSelNb) (hReadSafe hBnd hOwnerS hOwnerNb hSelNb)
        cases value with
        | val val =>
          cases val with
          | onlyTypeDef body =>
            rw [safe] at hSelfSafe
            have hBodyTrue : safe true ⟨m', body, captured⟩ := hSelfSafe.1
            have hMemTrue : safe true ⟨m', .TOnlyMember body body, captured⟩ := by
              rw [safe]; exact ⟨⟨hBodyTrue, hBodyTrue⟩, hSelfSafe.2⟩
            have hSelNb : nonBot ⟨m', .TOnlySelection (.val (.onlyTypeDef body)), captured⟩ = true := by
              rw [nonBot]; exact safeTrueNonBot _ hBodyTrue
            exact hInheritSafe (safeTrueFalse _ hMemTrue) (by simp [nonBot]) hSelNb
          | _ => exact hAbs (by simp [nonBot])
        | ref carrier under =>
          dsimp only
          cases hCap : captured under.sourceIndex.down with
          | none =>
            have hSelNb : nonBot ⟨m', .TOnlySelection (.ref carrier under), captured⟩ = true := by
              rw [nonBot]; split
              · next _ _ _ _ hCap2 => rw [hCap] at hCap2; cases hCap2
              · rfl
            cases hGet : context under.sourceIndex.down with
            | none => exact hAbs hSelNb
            | some typ =>
              have hTyp := safeEntriesGet hCtx hGet
              exact hInheritSafe hTyp.1 hTyp.2 hSelNb
          | some cap =>
            rw [safe] at hSelfSafe
            have hCapCase := safeCapsGet hSelfSafe.2 hCap
            unfold safeCapEntry at hCapCase
            rcases hCapCase with ⟨hCapS, hCapNb⟩ | hExact
            · have hSelNb : nonBot ⟨m', .TOnlySelection (.ref carrier under), captured⟩ = true := by
                rw [nonBot]
                split
                · next m'' _ upper cCap hCap2 =>
                  cases Option.some.inj (hCap.symm.trans hCap2)
                  rw [safe] at hCapS
                  exact safeTrueNonBot _ hCapS.1.2
                · rfl
              exact hReadSafe trivial hCapS hCapNb hSelNb
            · rcases cap with ⟨m'', cVal, cCap⟩
              cases cVal with
              | TOnlyMember lower upper =>
                dsimp only at hExact
                rcases hExact with ⟨hEqVal, hUpS⟩
                cases hEqVal
                dsimp only
                unfold withResult
                cases hMb : CompilerTyp.memberBounds ⟨m'', .TOnlyMember lower lower, cCap⟩ context .empty k' with
                | outOfFuel => exact hOut
                | yield res =>
                  have hEq := memberBoundsExactEmpty hMb
                  subst res
                  cases hNb : nonBot ⟨m'', lower, cCap⟩ with
                    | true =>
                      have hSelNb : nonBot ⟨m', .TOnlySelection (.ref carrier under), captured⟩ = true := by
                        rw [nonBot]
                        split
                        · next _ _ _ _ hCap2 => cases Option.some.inj (hCap.symm.trans hCap2); exact hNb
                        · next hNe => exact (hNe _ _ _ _ hCap).elim
                      exact hUseTrue hSelNb hUpS hNb (λ hTrue => by
                        rw [safe] at hTrue; have hT := hTrue.1
                        split at hT
                        · next _ _ _ _ hCap2 => cases Option.some.inj (hCap.symm.trans hCap2); exact hT
                        · next hNe => exact (hNe _ _ _ _ hCap).elim)
                    | false =>
                      have hSelNb : nonBot ⟨m', .TOnlySelection (.ref carrier under), captured⟩ = false := by
                        rw [nonBot]
                        split
                        · next _ _ _ _ hCap2 => cases Option.some.inj (hCap.symm.trans hCap2); exact hNb
                        · next hNe => exact (hNe _ _ _ _ hCap).elim
                      exact hUseFalse hSelNb hUpS hNb hUpS hNb
              | _ => cases hExact
    have mbS : memberBoundsNoBotAt (k + 1) := by
      intro self context bounds nested hCtx hBnd hSafe
      have hSafeF : safe false self := by
        cases nested with
        | false => exact hSafe
        | true => exact safeTrueFalse _ hSafe
      let direct :=
        match self.value with
        | .TOnlySelection value =>
          CompilerTyp.withSelection value self.captured context bounds none
            (λ iv => CompilerTyp.memberBounds iv.2 context bounds k) k
        | .TAnd left right =>
          mergeResults false (mergeIv false) (CompilerTyp.memberBounds { self with value := left } context bounds k)
            (λ _ => CompilerTyp.memberBounds { self with value := right } context bounds k)
        | .TOr left right =>
          mergeResults true (mergeIv true) (CompilerTyp.memberBounds { self with value := left } context bounds k)
            (λ _ => CompilerTyp.memberBounds { self with value := right } context bounds k)
        | _ => .yield (CompilerTyp.declaredMember self)
      have hDirect :
          (∀ {iv}, direct = .yield (some iv) → goodInterval nested self iv) ∧
          (nonBot self = false → direct ≠ .yield none) := by
        dsimp only [direct]
        rcases self with ⟨m', val, cap⟩
        cases val with
        | TBot =>
          constructor
          · intro iv h
            cases Option.some.inj (Rec.Outcome.yield.inj h)
            rw [safe] at hSafe
            cases nested with
            | true => cases hSafe.1
            | false =>
              unfold goodInterval
              simp only [nonBot, Bool.false_eq_true, ↓reduceIte]
              exact ⟨rfl, by simp only [safe]; exact ⟨trivial, hSafe.2⟩⟩
          · intro _ h; cases Rec.Outcome.yield.inj h
        | TOnlyMember lower upper =>
          constructor
          · intro iv h
            cases Option.some.inj (Rec.Outcome.yield.inj h)
            rw [safe] at hSafe
            unfold goodInterval
            cases nested with
            | true => exact hSafe.1
            | false =>
              have hNb : nonBot ⟨m', .TOnlyMember lower upper, cap⟩ = true := by simp [nonBot]
              simp only [hNb, ↓reduceIte]
              exact ⟨hSafe.1.1.1, hSafe.1.1.2, hSafe.1.2⟩
          · intro hNb; simp [nonBot] at hNb
        | TAnd left right =>
          rw [safe] at hSafe
          have hL := ih.memberBounds hCtx hBnd hSafe.1.1
          have hR := ih.memberBounds hCtx hBnd hSafe.1.2
          constructor
          · intro iv h
            dsimp only at h
            unfold mergeResults at h
            cases hML : CompilerTyp.memberBounds ⟨m', left, cap⟩ context bounds k with
            | outOfFuel =>
              rw [hML] at h
              cases hMR : CompilerTyp.memberBounds ⟨m', right, cap⟩ context bounds k with
              | outOfFuel => rw [hMR] at h; cases h
              | yield r => rw [hMR] at h; cases r <;> cases h
            | yield l =>
              rw [hML] at h
              cases l with
              | none =>
                have hGr := hR.1 h
                unfold goodInterval at hGr ⊢
                cases nested with
                | true => exact hGr
                | false =>
                  have hNbL : nonBot ⟨m', left, cap⟩ = true := by
                    cases hN : nonBot ⟨m', left, cap⟩ with
                    | true => rfl
                    | false => exact (hL.2 hN hML).elim
                  have hEq : nonBot ⟨m', .TAnd left right, cap⟩ = nonBot ⟨m', right, cap⟩ := by
                    rw [nonBot, hNbL, Bool.true_and]
                  simpa only [hEq] using hGr
              | some ivL =>
                cases hMR : CompilerTyp.memberBounds ⟨m', right, cap⟩ context bounds k with
                | outOfFuel => rw [hMR] at h; cases h
                | yield r =>
                  rw [hMR] at h
                  cases r with
                  | none =>
                    cases Option.some.inj (Rec.Outcome.yield.inj h)
                    have hGl := hL.1 hML
                    unfold goodInterval at hGl ⊢
                    cases nested with
                    | true => exact hGl
                    | false =>
                      have hNbR : nonBot ⟨m', right, cap⟩ = true := by
                        cases hN : nonBot ⟨m', right, cap⟩ with
                        | true => rfl
                        | false => exact (hR.2 hN hMR).elim
                      have hEq : nonBot ⟨m', .TAnd left right, cap⟩ = nonBot ⟨m', left, cap⟩ := by
                        rw [nonBot, hNbR, Bool.and_true]
                      simpa only [hEq] using hGl
                  | some ivR =>
                    cases Option.some.inj (Rec.Outcome.yield.inj h)
                    have hGl := hL.1 hML
                    have hGr := hR.1 hMR
                    unfold goodInterval at hGl hGr ⊢
                    cases nested with
                    | true => exact (hMergeIv false).1 hGl hGr
                    | false =>
                      cases hNbL : nonBot ⟨m', left, cap⟩ with
                      | false =>
                        simp only [hNbL, Bool.false_eq_true, ↓reduceIte] at hGl
                        have hNb : nonBot ⟨m', .TAnd left right, cap⟩ = false := by
                          rw [nonBot, hNbL, Bool.false_and]
                        simp only [hNb, Bool.false_eq_true, ↓reduceIte, mergeIv, hGl.1]
                        exact ⟨trivial, hGl.2⟩
                      | true =>
                        simp only [hNbL, ↓reduceIte] at hGl
                        cases hNbR : nonBot ⟨m', right, cap⟩ with
                        | false =>
                          simp only [hNbR, Bool.false_eq_true, ↓reduceIte] at hGr
                          have hNb : nonBot ⟨m', .TAnd left right, cap⟩ = false := by
                            rw [nonBot, hNbR, Bool.and_false]
                          simp only [hNb, Bool.false_eq_true, ↓reduceIte, mergeIv, notBotIv hGl.2.2, hGr.1]
                          exact ⟨trivial, hGr.2⟩
                        | true =>
                          simp only [hNbR, ↓reduceIte] at hGr
                          have hNb : nonBot ⟨m', .TAnd left right, cap⟩ = true := by
                            rw [nonBot, hNbL, hNbR]; rfl
                          simp only [hNb, ↓reduceIte]
                          exact (hMergeIv false).2 hGl hGr
          · intro hNb hNone
            rw [nonBot, Bool.and_eq_false_iff] at hNb
            dsimp only at hNone
            unfold mergeResults at hNone
            cases hML : CompilerTyp.memberBounds ⟨m', left, cap⟩ context bounds k with
            | outOfFuel =>
              rw [hML] at hNone
              cases hMR : CompilerTyp.memberBounds ⟨m', right, cap⟩ context bounds k with
              | outOfFuel => rw [hMR] at hNone; cases hNone
              | yield r => rw [hMR] at hNone; cases r <;> cases hNone
            | yield l =>
              rw [hML] at hNone
              cases l with
              | none =>
                rcases hNb with hL0 | hR0
                · exact hL.2 hL0 hML
                · exact hR.2 hR0 hNone
              | some _ =>
                cases hMR : CompilerTyp.memberBounds ⟨m', right, cap⟩ context bounds k with
                | outOfFuel => rw [hMR] at hNone; cases hNone
                | yield r => rw [hMR] at hNone; cases r <;> cases hNone
        | TOr left right =>
          rw [safe] at hSafe hSafeF
          have hL := ih.memberBounds hCtx hBnd hSafeF.1.1
          have hR := ih.memberBounds hCtx hBnd hSafeF.1.2
          constructor
          · intro iv h
            dsimp only at h
            unfold mergeResults at h
            cases hML : CompilerTyp.memberBounds ⟨m', left, cap⟩ context bounds k with
            | outOfFuel =>
              rw [hML] at h
              cases hMR : CompilerTyp.memberBounds ⟨m', right, cap⟩ context bounds k with
              | outOfFuel => rw [hMR] at h; cases h
              | yield r => rw [hMR] at h; cases r <;> cases h
            | yield l =>
              rw [hML] at h
              cases l with
              | none => cases h
              | some ivL =>
                cases hMR : CompilerTyp.memberBounds ⟨m', right, cap⟩ context bounds k with
                | outOfFuel => rw [hMR] at h; cases h
                | yield r =>
                  rw [hMR] at h
                  cases r with
                  | none => cases h
                  | some ivR =>
                    cases Option.some.inj (Rec.Outcome.yield.inj h)
                    cases nested with
                    | false =>
                      have hGl := hL.1 hML
                      have hGr := hR.1 hMR
                      unfold goodInterval at hGl hGr ⊢
                      cases hNbL : nonBot ⟨m', left, cap⟩ with
                      | false =>
                        simp only [hNbL, Bool.false_eq_true, ↓reduceIte] at hGl
                        have hEq : nonBot ⟨m', .TOr left right, cap⟩ = nonBot ⟨m', right, cap⟩ := by
                          rw [nonBot, hNbL, Bool.false_or]
                        simp only [hEq, mergeIv, hGl.1, ↓reduceIte]
                        exact hGr
                      | true =>
                        simp only [hNbL, ↓reduceIte] at hGl
                        have hNb : nonBot ⟨m', .TOr left right, cap⟩ = true := by
                          rw [nonBot, hNbL, Bool.true_or]
                        simp only [hNb, ↓reduceIte]
                        cases hNbR : nonBot ⟨m', right, cap⟩ with
                        | false =>
                          simp only [hNbR, Bool.false_eq_true, ↓reduceIte] at hGr
                          simp only [mergeIv, notBotIv hGl.2.2, Bool.false_eq_true, ↓reduceIte, hGr.1]
                          exact hGl
                        | true =>
                          simp only [hNbR, ↓reduceIte] at hGr
                          exact (hMergeIv true).2 hGl hGr
                    | true =>
                      rcases hSafe.1 with ⟨hOrNb, hLT, hRT, _, _⟩
                      cases hNbL : nonBot ⟨m', left, cap⟩ with
                      | true =>
                        have hGl := (ih.memberBounds hCtx hBnd (hLT hNbL)).1 hML
                        cases hNbR : nonBot ⟨m', right, cap⟩ with
                        | true =>
                          have hGr := (ih.memberBounds hCtx hBnd (hRT hNbR)).1 hMR
                          exact (hMergeIv true).1 hGl hGr
                        | false =>
                          have hGr := hR.1 hMR
                          unfold goodInterval at hGl hGr ⊢
                          simp only [hNbR, Bool.false_eq_true, ↓reduceIte] at hGr
                          simp only [mergeIv, notBotIv hGl.2, Bool.false_eq_true, ↓reduceIte, hGr.1]
                          exact hGl
                      | false =>
                        have hNbR : nonBot ⟨m', right, cap⟩ = true := by
                          rcases hOrNb with h1 | h2
                          · rw [hNbL] at h1; cases h1
                          · exact h2
                        have hGr := (ih.memberBounds hCtx hBnd (hRT hNbR)).1 hMR
                        have hGl := hL.1 hML
                        unfold goodInterval at hGl hGr ⊢
                        simp only [hNbL, Bool.false_eq_true, ↓reduceIte] at hGl
                        simp only [mergeIv, hGl.1, ↓reduceIte]
                        exact hGr
          · intro hNb hNone
            rw [nonBot, Bool.or_eq_false_iff] at hNb
            dsimp only at hNone
            unfold mergeResults at hNone
            cases hML : CompilerTyp.memberBounds ⟨m', left, cap⟩ context bounds k with
            | outOfFuel =>
              rw [hML] at hNone
              cases hMR : CompilerTyp.memberBounds ⟨m', right, cap⟩ context bounds k with
              | outOfFuel => rw [hMR] at hNone; cases hNone
              | yield r =>
                rw [hMR] at hNone
                cases r with
                | some _ => cases hNone
                | none => exact hR.2 hNb.2 hMR
            | yield l =>
              rw [hML] at hNone
              cases l with
              | none => exact hL.2 hNb.1 hML
              | some _ =>
                cases hMR : CompilerTyp.memberBounds ⟨m', right, cap⟩ context bounds k with
                | outOfFuel => rw [hMR] at hNone; cases hNone
                | yield r =>
                  rw [hMR] at hNone
                  cases r with
                  | none => exact hR.2 hNb.2 hMR
                  | some _ => cases hNone
        | TOnlySelection pure =>
          refine hSelBound
            (λ res => (∀ {iv}, res = .yield (some iv) → goodInterval nested ⟨m', .TOnlySelection pure, cap⟩ iv) ∧
              (nonBot ⟨m', .TOnlySelection pure, cap⟩ = false → res ≠ .yield none))
            hCtx hBnd hSafeF
            ⟨λ {_} h => (by cases h), λ _ h => (by cases h)⟩
            (λ hNb => ⟨λ {_} h => (by cases Rec.Outcome.yield.inj h), λ hF _ => by rw [hNb] at hF; cases hF⟩)
            (λ h => by cases h)
            (λ hNb hUpS hUpNb hUpT =>
              ⟨λ {_} hRes => by
                cases nested with
                | true => exact (ih.memberBounds hCtx hBnd (hUpT hSafe)).1 hRes
                | false =>
                  have hG := (ih.memberBounds hCtx hBnd hUpS).1 hRes
                  unfold goodInterval at hG ⊢
                  simp only [hNb, hUpNb, ↓reduceIte] at hG ⊢
                  exact hG,
                λ hF _ => by rw [hNb] at hF; cases hF⟩)
            (λ hNb _ _ hUpS hUpNb =>
              ⟨λ {_} hRes => by
                cases nested with
                | true => have := safeTrueNonBot _ hSafe; rw [hNb] at this; cases this
                | false =>
                  have hG := (ih.memberBounds hCtx hBnd hUpS).1 hRes
                  unfold goodInterval at hG ⊢
                  simp only [hNb, hUpNb, Bool.false_eq_true, ↓reduceIte] at hG ⊢
                  exact hG,
                λ _ => (ih.memberBounds hCtx hBnd hUpS).2 hUpNb⟩)
        | _ =>
          constructor
          · intro iv h; cases Rec.Outcome.yield.inj h
          · intro hNb; simp [nonBot] at hNb
      let via := CompilerTyp.viaBounds context bounds none (mergeResults false (mergeIv false))
        (λ lower upper remaining =>
          andThen (CompilerTyp.memberBounds upper context remaining k) (λ value =>
            (CompilerTyp.subtypeWith self lower context remaining remaining k).map (λ accepted =>
              if accepted.down then some value else none))) k false bounds
      have hViaRes : ∀ {iv}, via = .yield (some iv) → safe true iv.1 ∧ safe true iv.2 := by
        refine ih.viaBounds
          (λ (res : Rec.Outcome (Option CompilerTyp.MemberInterval)) =>
            ∀ {iv}, res = .yield (some iv) → safe true iv.1 ∧ safe true iv.2)
          hCtx hBnd hBnd (λ {_} h => by cases h) (λ {_} h => by cases Rec.Outcome.yield.inj h)
          (λ {first rest} hF hR {_} hM => by
            unfold mergeResults at hM
            cases h1 : first with
            | outOfFuel =>
              rw [h1] at hM
              cases h2 : rest () with
              | outOfFuel => rw [h2] at hM; cases hM
              | yield r => rw [h2] at hM; cases r <;> cases hM
            | yield l =>
              rw [h1] at hM
              cases l with
              | none => exact hR hM
              | some ivL =>
                cases h2 : rest () with
                | outOfFuel => rw [h2] at hM; cases hM
                | yield r =>
                  rw [h2] at hM
                  cases r with
                  | none => cases Option.some.inj (Rec.Outcome.yield.inj hM); exact hF h1
                  | some ivR => cases Option.some.inj (Rec.Outcome.yield.inj hM); exact (hMergeIv false).1 (hF h1) (hR h2))
          (λ {lo hi rem} hRem _ _ hUpT {_} hUse => by
            unfold andThen withResult at hUse
            cases hMb : CompilerTyp.memberBounds hi context rem k with
            | outOfFuel => rw [hMb] at hUse; cases hUse
            | yield res =>
              rw [hMb] at hUse
              cases res with
              | none => cases Rec.Outcome.yield.inj hUse
              | some ivU =>
                dsimp only [Rec.Outcome.flatMap, Option.elim] at hUse
                cases hSub : CompilerTyp.subtypeWith self lo context rem rem k with
                | outOfFuel => rw [hSub] at hUse; cases hUse
                | yield acc =>
                  rw [hSub] at hUse
                  dsimp only [Rec.Outcome.map] at hUse
                  cases hAcc : acc.down with
                  | false =>
                    simp only [hAcc, Bool.false_eq_true, ↓reduceIte] at hUse
                    cases Rec.Outcome.yield.inj hUse
                  | true =>
                    simp only [hAcc, ↓reduceIte] at hUse
                    cases Option.some.inj (Rec.Outcome.yield.inj hUse)
                    exact (ih.memberBounds hCtx hRem hUpT).1 hMb)
      have hMbSucc : CompilerTyp.memberBounds self context bounds (k + 1) =
          (CompilerTyp.viaBounds context bounds (⟨false⟩ : CompilerTyp.Subtyping) (CompilerTyp.combine ⟨true⟩)
            (λ _ upper _ => (CompilerTyp.memberBounds upper context .empty k).map (λ result => ⟨result.isSome⟩))
            k (declared := true)).flatMap (λ mayInherit =>
            if !mayInherit.down then direct else mergeResults false (mergeIv false) direct (λ _ => via)) := by
        dsimp only [direct, via, mergeIv]
        unfold CompilerTyp.memberBounds
        conv => lhs; unfold CompilerTyp.project
        simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
        rfl
      rw [hMbSucc]
      dsimp only [Rec.Outcome.flatMap]
      split
      · next mayInherit _ =>
        cases mayInherit.down with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          exact hDirect
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          constructor
          · intro iv h
            unfold mergeResults at h
            cases hD : direct with
            | outOfFuel =>
              rw [hD] at h
              cases hV : via with
              | outOfFuel => rw [hV] at h; cases h
              | yield r => rw [hV] at h; cases r <;> cases h
            | yield d =>
              rw [hD] at h
              cases d with
              | none =>
                have hV := hViaRes h
                unfold goodInterval
                cases nested with
                | true => exact hV
                | false =>
                  have hNb : nonBot self = true := by
                    cases hN : nonBot self with
                    | true => rfl
                    | false => exact (hDirect.2 hN hD).elim
                  simp only [hNb, ↓reduceIte]
                  exact ⟨λ _ => hV.1, safeTrueFalse _ hV.1, hV.2⟩
              | some ivD =>
                cases hV : via with
                | outOfFuel => rw [hV] at h; cases h
                | yield v =>
                  rw [hV] at h
                  cases v with
                  | none => cases Option.some.inj (Rec.Outcome.yield.inj h); exact hDirect.1 hD
                  | some ivV =>
                    cases Option.some.inj (Rec.Outcome.yield.inj h)
                    have hGD := hDirect.1 hD
                    have hGV := hViaRes hV
                    unfold goodInterval at hGD ⊢
                    cases nested with
                    | true => exact (hMergeIv false).1 hGD hGV
                    | false =>
                      cases hNb : nonBot self with
                      | false =>
                        simp only [hNb, Bool.false_eq_true, ↓reduceIte] at hGD ⊢
                        simp only [mergeIv, hGD.1, Bool.false_eq_true, ↓reduceIte]
                        exact ⟨trivial, hGD.2⟩
                      | true =>
                        simp only [hNb, ↓reduceIte] at hGD ⊢
                        exact (hMergeIv false).2 hGD ⟨λ _ => hGV.1, safeTrueFalse _ hGV.1, hGV.2⟩
          · intro hNb hNone
            unfold mergeResults at hNone
            cases hD : direct with
            | outOfFuel =>
              rw [hD] at hNone
              cases hV : via with
              | outOfFuel => rw [hV] at hNone; cases hNone
              | yield r => rw [hV] at hNone; cases r <;> cases hNone
            | yield d =>
              rw [hD] at hNone
              cases d with
              | none => exact hDirect.2 hNb hD
              | some _ =>
                cases hV : via with
                | outOfFuel => rw [hV] at hNone; cases hNone
                | yield r => rw [hV] at hNone; cases r <;> cases hNone
      · exact ⟨λ {_} h => (by cases h), λ _ h => (by cases h)⟩
    have splitS : splitLatticeNoBotAt (k + 1) := by
      intro self context bounds union check hCtx hBnd hSafe hNb hCheck
      rcases self with ⟨m', val, cap⟩
      unfold CompilerTyp.splitLattice
      dsimp only
      have hSplit (headUnion : Bool) (left right : Typ m')
          (hL : safe false ⟨m', left, cap⟩) (hR : safe false ⟨m', right, cap⟩)
          (hEq : (if headUnion then nonBot ⟨m', left, cap⟩ || nonBot ⟨m', right, cap⟩
            else nonBot ⟨m', left, cap⟩ && nonBot ⟨m', right, cap⟩) = union) :
          (if union == headUnion then check ⟨m', left, cap⟩ ⟨m', right, cap⟩
            else CompilerTyp.combine ⟨true⟩
              (CompilerTyp.splitLattice ⟨m', left, cap⟩ context bounds union
                (λ first second => check (CompilerTyp.mergeTypes headUnion first ⟨m', right, cap⟩)
                  (CompilerTyp.mergeTypes headUnion second ⟨m', right, cap⟩)) k)
              (λ _ => CompilerTyp.splitLattice ⟨m', right, cap⟩ context bounds union
                (λ first second => check (CompilerTyp.mergeTypes headUnion first ⟨m', left, cap⟩)
                  (CompilerTyp.mergeTypes headUnion second ⟨m', left, cap⟩)) k)) ≠ .yield ⟨true⟩ := by
        cases headUnion <;> cases union <;> simp only [↓reduceIte, Bool.false_eq_true] at hEq ⊢
        · rw [Bool.and_eq_false_iff] at hEq
          exact hCheck hL hR hEq
        · rw [Bool.and_eq_true] at hEq
          refine combineNotTrue (rest := λ _ => _)
            (ih.splitLattice hCtx hBnd hL hEq.1 (λ hF hS hOr => hCheck (safeMergeTypes (union := false) hF hR).1 (safeMergeTypes (union := false) hS hR).1 ?_))
            (ih.splitLattice hCtx hBnd hR hEq.2 (λ hF hS hOr => hCheck (safeMergeTypes (union := false) hF hL).1 (safeMergeTypes (union := false) hS hL).1 ?_))
          · rcases hOr with h1 | h2
            · exact .inl (by rw [nonBotMergeTypes, h1, hEq.2]; rfl)
            · exact .inr (by rw [nonBotMergeTypes, h2, hEq.2]; rfl)
          · rcases hOr with h1 | h2
            · exact .inl (by rw [nonBotMergeTypes, h1, hEq.1]; rfl)
            · exact .inr (by rw [nonBotMergeTypes, h2, hEq.1]; rfl)
        · rw [Bool.or_eq_false_iff] at hEq
          refine combineNotTrue (rest := λ _ => _)
            (ih.splitLattice hCtx hBnd hL hEq.1 (λ hF hS hOr => hCheck (safeMergeTypes (union := true) hF hR).1 (safeMergeTypes (union := true) hS hR).1 ?_))
            (ih.splitLattice hCtx hBnd hR hEq.2 (λ hF hS hOr => hCheck (safeMergeTypes (union := true) hF hL).1 (safeMergeTypes (union := true) hS hL).1 ?_))
          · rcases hOr with h1 | h2
            · exact .inl (by rw [nonBotMergeTypes, h1, hEq.2]; rfl)
            · exact .inr (by rw [nonBotMergeTypes, h2, hEq.2]; rfl)
          · rcases hOr with h1 | h2
            · exact .inl (by rw [nonBotMergeTypes, h1, hEq.1]; rfl)
            · exact .inr (by rw [nonBotMergeTypes, h2, hEq.1]; rfl)
        · rw [Bool.or_eq_true] at hEq
          exact hCheck hL hR hEq
      cases val with
      | TOr left right =>
        rw [safe] at hSafe
        rw [nonBot] at hNb
        exact hSplit true left right hSafe.1.1 hSafe.1.2 hNb
      | TAnd left right =>
        rw [safe] at hSafe
        rw [nonBot] at hNb
        exact hSplit false left right hSafe.1.1 hSafe.1.2 hNb
      | TOnlySelection pure =>
        exact hSelBound (λ res => res ≠ .yield (⟨true⟩ : CompilerTyp.Subtyping)) hCtx hBnd hSafe
          (λ h => by cases h) (λ _ h => by cases h)
          (λ {_} hEq {_ _} hA hB => by cases Option.some.inj hEq; exact combineNotTrue hA hB)
          (λ hT hUpS hUpNb _ => by
            cases union with
            | false => rw [hT] at hNb; cases hNb
            | true => exact ih.splitLattice hCtx hBnd hUpS hUpNb hCheck)
          (λ hF hLoS hLoNb _ _ => by
            cases union with
            | true => rw [hF] at hNb; cases hNb
            | false => exact ih.splitLattice hCtx hBnd hLoS hLoNb hCheck)
      | _ => intro h; cases h
    have subS : subtypeWithNoBotAt (k + 1) := by
      intro left right context scope bounds hCtx hBnd hLS hLNb hRS hRNb
      unfold CompilerTyp.subtypeWith
      dsimp only
      have hLeftSide :
          (match left.value, true with
            | .TAnd l r, true
            | .TOr l r, false =>
              CompilerTyp.combine (⟨true⟩ : CompilerTyp.Subtyping)
                (CompilerTyp.subtypeWith { left with value := l } right context scope bounds k) (λ _ =>
                CompilerTyp.combine (⟨true⟩ : CompilerTyp.Subtyping)
                  (CompilerTyp.subtypeWith { left with value := r } right context scope bounds k) (λ _ =>
                  CompilerTyp.splitLattice left context bounds true
                    (λ a b => CompilerTyp.combine (⟨false⟩ : CompilerTyp.Subtyping)
                      (CompilerTyp.subtypeWith a right context scope bounds k)
                      (λ _ => CompilerTyp.subtypeWith b right context scope bounds k)) k))
            | .TOnlySelection value, _ =>
              CompilerTyp.withSelection value left.captured context bounds (⟨false⟩ : CompilerTyp.Subtyping)
                (λ (_, bound) => CompilerTyp.subtypeWith bound right context scope bounds k) k
                (some (CompilerTyp.combine (⟨true⟩ : CompilerTyp.Subtyping)))
            | _, _ => .yield (⟨false⟩ : CompilerTyp.Subtyping)) ≠ .yield ⟨true⟩ := by
        rcases left with ⟨lm, lval, lcap⟩
        cases lval with
        | TAnd l r =>
          have hLS' := hLS
          rw [safe] at hLS'
          have hLNb' := hLNb
          rw [nonBot, Bool.and_eq_true] at hLNb'
          exact combineNotTrue (ih.subtypeWith hCtx hBnd hLS'.1.1 hLNb'.1 hRS hRNb)
            (combineNotTrue (ih.subtypeWith hCtx hBnd hLS'.1.2 hLNb'.2 hRS hRNb)
              (ih.splitLattice hCtx hBnd hLS hLNb
                (λ hA hB hOr => combineNotTrueFalse (by
                  rcases hOr with h1 | h2
                  · exact .inl (ih.subtypeWith hCtx hBnd hA h1 hRS hRNb)
                  · exact .inr (ih.subtypeWith hCtx hBnd hB h2 hRS hRNb)))))
        | TOnlySelection pure =>
          exact hSelBound (λ res => res ≠ .yield (⟨true⟩ : CompilerTyp.Subtyping)) hCtx hBnd hLS
            (λ h => by cases h) (λ _ h => by cases h)
            (λ {_} hEq {_ _} hA hB => by cases Option.some.inj hEq; exact combineNotTrue hA hB)
            (λ _ hUpS hUpNb _ => ih.subtypeWith hCtx hBnd hUpS hUpNb hRS hRNb)
            (λ hF _ _ _ _ => by rw [hF] at hLNb; cases hLNb)
        | _ => intro h; cases h
      have hRightSide :
          (match right.value, false with
            | .TAnd l r, true
            | .TOr l r, false =>
              CompilerTyp.combine (⟨true⟩ : CompilerTyp.Subtyping)
                (CompilerTyp.subtypeWith left { right with value := l } context scope bounds k) (λ _ =>
                CompilerTyp.combine (⟨true⟩ : CompilerTyp.Subtyping)
                  (CompilerTyp.subtypeWith left { right with value := r } context scope bounds k) (λ _ =>
                  CompilerTyp.splitLattice right context bounds false
                    (λ a b => CompilerTyp.combine (⟨false⟩ : CompilerTyp.Subtyping)
                      (CompilerTyp.subtypeWith left a context scope bounds k)
                      (λ _ => CompilerTyp.subtypeWith left b context scope bounds k)) k))
            | .TOnlySelection value, _ =>
              CompilerTyp.withSelection value right.captured context bounds (⟨false⟩ : CompilerTyp.Subtyping)
                (λ (lower, _) => CompilerTyp.subtypeWith left lower context scope bounds k) k
                (some (CompilerTyp.combine (⟨true⟩ : CompilerTyp.Subtyping)))
            | _, _ => .yield (⟨false⟩ : CompilerTyp.Subtyping)) ≠ .yield ⟨true⟩ := by
        rcases right with ⟨rm, rval, rcap⟩
        cases rval with
        | TOr l r =>
          rcases hRS with hBot | hRS'
          · cases hBot
          · have hRS'' := hRS'
            rw [safe] at hRS''
            have hRNb' := hRNb
            rw [nonBot, Bool.or_eq_false_iff] at hRNb'
            exact combineNotTrue (ih.subtypeWith hCtx hBnd hLS hLNb (.inr hRS''.1.1) hRNb'.1)
              (combineNotTrue (ih.subtypeWith hCtx hBnd hLS hLNb (.inr hRS''.1.2) hRNb'.2)
                (ih.splitLattice hCtx hBnd hRS' hRNb
                  (λ hA hB hOr => combineNotTrueFalse (by
                    rcases hOr with h1 | h2
                    · exact .inl (ih.subtypeWith hCtx hBnd hLS hLNb (.inr hA) h1)
                    · exact .inr (ih.subtypeWith hCtx hBnd hLS hLNb (.inr hB) h2)))))
        | TOnlySelection pure =>
          rcases hRS with hBot | hRS'
          · cases hBot
          · exact hSelBound (λ res => res ≠ .yield (⟨true⟩ : CompilerTyp.Subtyping)) hCtx hBnd hRS'
              (λ h => by cases h) (λ _ h => by cases h)
              (λ {_} hEq {_ _} hA hB => by cases Option.some.inj hEq; exact combineNotTrue hA hB)
              (λ hT _ _ _ => by rw [hT] at hRNb; cases hRNb)
              (λ _ hLoS hLoNb _ _ => ih.subtypeWith hCtx hBnd hLS hLNb (.inr hLoS) hLoNb)
        | _ => intro h; cases h
      have hSides := combineNotTrue (rest := λ _ => _) hLeftSide hRightSide
      refine combineNotTrue ?_ ?_
      · rcases left with ⟨lm, lval, lcap⟩
        rcases right with ⟨rm, rval, rcap⟩
        cases lval with
        | TBot => simp [nonBot] at hLNb
        | TOr l r =>
          cases rval with
          | TTop => simp [nonBot] at hRNb
          | _ =>
            rw [safe] at hLS
            rw [nonBot, Bool.or_eq_true] at hLNb
            dsimp only
            exact combineNotTrueFalse (by
              rcases hLNb with h1 | h2
              · exact .inl (ih.subtypeWith hCtx hBnd hLS.1.1 h1 hRS hRNb)
              · exact .inr (ih.subtypeWith hCtx hBnd hLS.1.2 h2 hRS hRNb))
        | TOnlySelection lhs =>
          cases rval with
          | TTop
          | TLit
          | TOnlyMember _ _
          | TFn _ _ => simp [nonBot] at hRNb
          | TAnd l r =>
            rcases hRS with hBot | hRS'
            · cases hBot
            · rw [safe] at hRS'
              rw [nonBot, Bool.and_eq_false_iff] at hRNb
              dsimp only
              exact combineNotTrueFalse (by
                rcases hRNb with h1 | h2
                · exact .inl (ih.subtypeWith hCtx hBnd hLS hLNb (.inr hRS'.1.1) h1)
                · exact .inr (ih.subtypeWith hCtx hBnd hLS hLNb (.inr hRS'.1.2) h2))
          | TOnlySelection rhs =>
            cases lhs with
            | ref _ l =>
              cases rhs with
              | ref _ r =>
                have hCapNotNone : (rcap r.sourceIndex.down).isNone = false := by
                  rw [nonBot] at hRNb
                  split at hRNb
                  · next _ _ _ _ hC => rw [hC]; rfl
                  · cases hRNb
                dsimp only
                split
                · next hCond =>
                  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hCond
                  have hEq := eq_of_beq hCond.1.1.1
                  rw [hEq, hCapNotNone] at hCond
                  cases hCond.1.2
                · exact hSides
              | _ => exact hSides
            | _ => cases rhs <;> exact hSides
          | _ => exact hSides
        | _ =>
          cases rval with
          | TTop
          | TLit
          | TOnlyMember _ _
          | TFn _ _ => simp [nonBot] at hRNb
          | TAnd l r =>
            rcases hRS with hBot | hRS'
            · cases hBot
            · rw [safe] at hRS'
              rw [nonBot, Bool.and_eq_false_iff] at hRNb
              dsimp only
              exact combineNotTrueFalse (by
                rcases hRNb with h1 | h2
                · exact .inl (ih.subtypeWith hCtx hBnd hLS hLNb (.inr hRS'.1.1) h1)
                · exact .inr (ih.subtypeWith hCtx hBnd hLS hLNb (.inr hRS'.1.2) h2))
          | _ => exact hSides
      · exact ih.viaBounds (λ res => res ≠ .yield (⟨true⟩ : CompilerTyp.Subtyping)) hCtx hBnd hBnd
          (λ h => by cases h) (λ h => by cases h) (λ {_ _} hA hB => combineNotTrue hA hB)
          (λ {lo hi _} hRem _ hLoF hHiT =>
            combineNotTrueFalse (by
              cases hNb : nonBot lo with
              | false => exact .inl (ih.subtypeWith hCtx hRem hLS hLNb (.inr hLoF) hNb)
              | true =>
                have hMerge := safeMergeTypes (union := false) hLS (safeTrueFalse _ hHiT)
                have hMergeNb : nonBot (CompilerTyp.mergeTypes false left hi) = true := by
                  rw [nonBotMergeTypes, hLNb, safeTrueNonBot _ hHiT]; rfl
                exact .inr (ih.subtypeWith hCtx hRem hMerge.1 hMergeNb hRS hRNb)))
    have emS : emitNoBotAt (k + 1) := by
      intro T context remaining empty merge use declared lower upper P hCtx hRem hOut hEmp hMerge hUse hLoT hLoF hHiT
      unfold CompilerTyp.viaBounds.emit
      dsimp only
      have hBody :
          P (if declared then use lower upper remaining
            else merge (use lower upper remaining) (λ _ =>
              (CompilerTyp.subtypeWith lower upper context .empty .empty k).flatMap (λ good =>
                if good.down then .yield empty else
                  withResult (CompilerTyp.memberBounds lower context remaining k) empty (λ (l₁, u₁) =>
                    withResult (CompilerTyp.memberBounds upper context remaining k) empty (λ (l₂, u₂) =>
                      (CompilerTyp.subtypeWith l₁ u₁ context remaining remaining k).flatMap (λ consistent =>
                        if !consistent.down then .yield empty else
                          let invert (source target witness : CompilerTyp) :=
                            (match lower.value with
                              | .TOnlyMember _ _ => Rec.Outcome.yield (⟨true⟩ : CompilerTyp.Subtyping)
                              | _ => CompilerTyp.subtypeWith (CompilerTyp.exactMember witness) lower context remaining remaining k).flatMap
                              (λ accepted => if accepted.down then
                                CompilerTyp.viaBounds.emit context empty merge use declared remaining source target k
                                else .yield empty)
                          merge (invert u₁ u₂ u₁) (λ _ => invert l₂ l₁ l₁))))))) := by
        cases declared with
        | true => simp only [↓reduceIte]; exact hUse hLoT hLoF hHiT
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply hMerge (hUse hLoT hLoF hHiT)
          cases CompilerTyp.subtypeWith lower upper context .empty .empty k with
          | outOfFuel => exact hOut
          | yield good =>
            dsimp only [Rec.Outcome.flatMap]
            cases good.down with
            | true => simp only [↓reduceIte]; exact hEmp
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              unfold withResult
              cases hMb₁ : CompilerTyp.memberBounds lower context remaining k with
              | outOfFuel => exact hOut
              | yield r₁ =>
                cases r₁ with
                | none => exact hEmp
                | some iv₁ =>
                  cases hMb₂ : CompilerTyp.memberBounds upper context remaining k with
                  | outOfFuel => exact hOut
                  | yield r₂ =>
                    cases r₂ with
                    | none => exact hEmp
                    | some iv₂ =>
                      dsimp only [Rec.Outcome.flatMap, Option.elim]
                      have hGood₂ := (ih.memberBounds hCtx hRem hHiT).1 hMb₂
                      unfold goodInterval at hGood₂
                      cases hNbLo : nonBot lower with
                      | false =>
                        have hGood₁ := (ih.memberBounds hCtx hRem hLoF).1 hMb₁
                        unfold goodInterval at hGood₁
                        simp only [hNbLo, Bool.false_eq_true, ↓reduceIte] at hGood₁
                        rcases iv₁ with ⟨⟨m₁, lv, lcap⟩, ⟨m₂, uv, ucap⟩⟩
                        rcases hGood₁ with ⟨hBotIv, hL₁Safe⟩
                        unfold CompilerTyp.isBottomInterval at hBotIv
                        cases lv with
                        | TTop =>
                          cases uv with
                          | TBot =>
                            dsimp only at hL₁Safe ⊢
                            cases hCon : CompilerTyp.subtypeWith ⟨m₁, .TTop, lcap⟩ ⟨m₂, .TBot, ucap⟩ context remaining remaining k with
                            | outOfFuel => exact hOut
                            | yield con =>
                              rcases con with ⟨con⟩
                              dsimp only
                              cases con with
                              | false => simp only [Bool.not_false, ↓reduceIte]; exact hEmp
                              | true =>
                                exact (ih.subtypeWith hCtx hRem hL₁Safe (by simp [nonBot]) (.inl rfl) (by simp [nonBot]) hCon).elim
                          | _ => cases hBotIv
                        | _ => cases hBotIv
                      | true =>
                        have hGood₁ := (ih.memberBounds hCtx hRem (hLoT hNbLo)).1 hMb₁
                        unfold goodInterval at hGood₁
                        cases CompilerTyp.subtypeWith iv₁.1 iv₁.2 context remaining remaining k with
                        | outOfFuel => exact hOut
                        | yield con =>
                          dsimp only
                          cases con.down with
                          | false => simp only [Bool.not_false, ↓reduceIte]; exact hEmp
                          | true =>
                            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                            have hInv {source target witness : CompilerTyp}
                                (hS : safe true source) (hT : safe true target) :
                                P ((match lower.value with
                                  | .TOnlyMember _ _ => Rec.Outcome.yield (⟨true⟩ : CompilerTyp.Subtyping)
                                  | _ => CompilerTyp.subtypeWith (CompilerTyp.exactMember witness) lower context remaining remaining k).flatMap
                                  (λ accepted => if accepted.down then
                                    CompilerTyp.viaBounds.emit context empty merge use false remaining source target k
                                    else .yield empty)) := by
                              cases (match lower.value with
                                | .TOnlyMember _ _ => Rec.Outcome.yield (⟨true⟩ : CompilerTyp.Subtyping)
                                | _ => CompilerTyp.subtypeWith (CompilerTyp.exactMember witness) lower context remaining remaining k) with
                              | outOfFuel => exact hOut
                              | yield acc =>
                                dsimp only [Rec.Outcome.flatMap]
                                cases acc.down with
                                | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact hEmp
                                | true =>
                                  simp only [↓reduceIte]
                                  exact ih.emit P hCtx hRem hOut hEmp hMerge hUse
                                    (λ _ => hS) (safeTrueFalse _ hS) hT
                            exact hMerge (rest := λ _ => _) (hInv (witness := iv₁.2) hGood₁.2 hGood₂.2)
                              (hInv (witness := iv₁.1) hGood₂.1 hGood₁.1)
      rcases lower with ⟨_, lowerVal, _⟩
      rcases upper with ⟨_, upperVal, _⟩
      cases lowerVal <;> cases upperVal <;> dsimp only <;> first | exact hEmp | exact hBody
    exact ⟨mbS, splitS, subS, emS, viaFrom mbS emS⟩

/-- Early-exit `forIn` over `List` preserves a yielded outcome when extended and exposes its witness. -/
private theorem forInEarlyExit {α β : Type}
    (step : (item : α) → (state : Option β × Unit) → Id (ForInStep (Option β × Unit)))
    (valid : ∀ (item : α) (state : Option β × Unit),
      (∃ r, step item state = pure (.done (some r, ()))) ∨ step item state = pure (.yield (none, ())))
    (items : List α) :
    (∀ (suffix : List α) {r} (_hit : (forIn items ((none : Option β), ()) step).run.1 = some r),
      (forIn (items ++ suffix) ((none : Option β), ()) step).run.1 = some r) ∧
    (∀ {r} (_hit : (forIn items ((none : Option β), ()) step).run.1 = some r),
      ∃ item ∈ items, step item (none, ()) = pure (.done (some r, ()))) := by
  induction items with
  | nil =>
    constructor
    · intro _ _ hit; cases hit
    · intro _ hit; cases hit
  | cons head tail ih =>
    constructor
    · intro suffix r hit
      simp only [List.cons_append, List.forIn_cons] at hit ⊢
      rcases valid head (none, ()) with ⟨r', hDone⟩ | hYield
      · rw [hDone] at hit ⊢; exact hit
      · rw [hYield] at hit ⊢; exact ih.1 suffix hit
    · intro r hit
      simp only [List.forIn_cons] at hit
      rcases valid head (none, ()) with ⟨r', hDone⟩ | hYield
      · rw [hDone] at hit
        cases Option.some.inj hit
        exact ⟨head, .head _, hDone⟩
      · rw [hYield] at hit
        obtain ⟨item, hMem, hItem⟩ := ih.2 hit
        exact ⟨item, .tail _ hMem, hItem⟩

/-- `noBottomBounds` is monotone in its element predicate. -/
private theorem noBottomBoundsMono {entries check₁ check₂}
    (step : ∀ (typ : CompilerTyp) (_ok : check₁ typ = true), check₂ typ = true)
    (ok : CompilerTyp.noBottomBounds entries check₁ = true) :
    CompilerTyp.noBottomBounds entries check₂ = true := by
  induction entries with
  | empty => rfl
  | set previous index entry ih =>
    unfold CompilerTyp.noBottomBounds at ok ⊢
    rw [Bool.and_eq_true] at ok ⊢
    exact ⟨step entry ok.1, ih ok.2⟩

section
variable {less more : Nat} (le : less ≤ more)
include le

/-- `CompilerTyp.noBottom` stays `true` at larger fuel budgets. -/
private theorem noBottomMonotone {self} (ok : CompilerTyp.noBottom self less = true) :
    CompilerTyp.noBottom self more = true := by
  induction less generalizing self more with
  | zero =>
    unfold CompilerTyp.noBottom at ok
    cases ok
  | succ k ih =>
    cases more with
    | zero => cases le
    | succ more =>
      unfold CompilerTyp.noBottom at ok ⊢
      rw [Bool.and_eq_true] at ok ⊢
      exact ⟨ok.1, noBottomBoundsMono (λ typ hTyp => ih (Nat.le_of_succ_le_succ le) hTyp) ok.2⟩

/-- Fuel monotonicity of `CompilerTyp.subtype`. -/
private theorem subtypeMonotone (self upper : CompilerTyp) (context : NatBindings CompilerTyp) :
    refines (self.subtype upper context less) (self.subtype upper context more) := by
  let step (attempt : Nat) (_state : Option (Rec.Outcome Bool) × Unit) :
      Id (ForInStep (Option (Rec.Outcome Bool) × Unit)) :=
    match CompilerTyp.subtypeWith self upper context context context attempt with
    | .yield accepted => pure (.done (some (.yield accepted.down), ()))
    | _ =>
      match context with
      | .set _ _ _ =>
        match CompilerTyp.subtypeWith self upper context .empty .empty attempt with
        | .yield ⟨false⟩ =>
          let equivalent := CompilerTyp.viaBounds context context ⟨true⟩ (CompilerTyp.combine ⟨false⟩)
            (λ lower bound _ =>
              let compare (left right : CompilerTyp) :=
                CompilerTyp.subtypeWith left right context .empty .empty attempt
              CompilerTyp.combine ⟨false⟩ (compare lower bound) (λ _ => compare bound lower))
            attempt true
          match equivalent with
          | .yield ⟨true⟩ => pure (.done (some (.yield false), ()))
          | _ => pure (.yield (none, ()))
        | _ => pure (.yield (none, ()))
      | _ => pure (.yield (none, ()))
  have hStepClassify (attempt : Nat) (state : Option (Rec.Outcome Bool) × Unit) :
      (∃ accepted, CompilerTyp.subtypeWith self upper context context context attempt = .yield accepted ∧
        step attempt state = pure (.done (some (.yield accepted.down), ()))) ∨
      step attempt state = pure (.done (some (.yield false), ())) ∨
      step attempt state = pure (.yield (none, ())) := by
    dsimp only [step]
    cases CompilerTyp.subtypeWith self upper context context context attempt with
    | yield accepted => exact .inl ⟨accepted, rfl, rfl⟩
    | outOfFuel =>
      cases hC : context with
      | empty => exact .inr (.inr rfl)
      | set prev idx val =>
        cases CompilerTyp.subtypeWith self upper (prev.set idx val) .empty .empty attempt with
        | outOfFuel => exact .inr (.inr rfl)
        | yield acc =>
          cases acc with
          | up b =>
            cases b with
            | true => exact .inr (.inr rfl)
            | false =>
              dsimp only
              split
              · exact .inr (.inl rfl)
              · exact .inr (.inr rfl)
  have hStepValid (attempt : Nat) (state : Option (Rec.Outcome Bool) × Unit) :
      (∃ r, step attempt state = pure (.done (some r, ()))) ∨ step attempt state = pure (.yield (none, ())) := by
    rcases hStepClassify attempt state with ⟨accepted, _, hDone⟩ | hFalse | hYield
    · exact .inl ⟨.yield accepted.down, hDone⟩
    · exact .inl ⟨.yield false, hFalse⟩
    · exact .inr hYield
  let loop (budget : Nat) : Rec.Outcome Bool :=
    match (forIn (List.range' 1 budget 1) ((none : Option (Rec.Outcome Bool)), ()) step).run.1 with
    | some r => r
    | none => .outOfFuel
  have hSubtypeEq (budget : Nat) :
      self.subtype upper context budget =
        match upper.value with
        | .TBot =>
          if CompilerTyp.noBottom self budget &&
              CompilerTyp.noBottomBounds context (λ typ => CompilerTyp.noBottom typ budget) then
            .yield false
          else loop budget
        | _ => loop budget := by
    unfold CompilerTyp.subtype
    cases upper.value <;> dsimp only
    all_goals try (split; · rfl)
    all_goals
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      simp only [Std.Legacy.Range.size, Nat.add_sub_cancel, Nat.div_one]
      have hFun : ∀ (f : (attempt : Nat) → (state : Option (Rec.Outcome Bool) × Unit) →
          Id (ForInStep (Option (Rec.Outcome Bool) × Unit))),
          (∀ attempt state, f attempt state = step attempt state) →
          forIn (List.range' 1 budget 1) ((none : Option (Rec.Outcome Bool)), ()) f =
            forIn (List.range' 1 budget 1) ((none : Option (Rec.Outcome Bool)), ()) step := by
        intro f hEq
        have h : f = step := funext (λ a => funext (λ s => hEq a s))
        rw [h]
      rw [hFun _ (λ attempt _ => by
        dsimp only [step]
        cases CompilerTyp.subtypeWith self upper context context context attempt with
        | yield _ => rfl
        | outOfFuel =>
          cases hC : context with
          | empty => rfl
          | set prev idx val =>
            cases CompilerTyp.subtypeWith self upper (prev.set idx val) .empty .empty attempt with
            | outOfFuel => rfl
            | yield acc =>
              cases acc with
              | up b =>
                cases b with
                | true => rfl
                | false =>
                  dsimp only
                  cases CompilerTyp.viaBounds (prev.set idx val) (prev.set idx val) ⟨true⟩
                    (CompilerTyp.combine ⟨false⟩)
                    (λ lower bound _ =>
                      let compare (left right : CompilerTyp) :=
                        CompilerTyp.subtypeWith left right (prev.set idx val) .empty .empty attempt
                      CompilerTyp.combine ⟨false⟩ (compare lower bound) (λ _ => compare bound lower))
                    attempt true with
                  | outOfFuel => rfl
                  | yield eqv =>
                    cases eqv with
                    | up b => cases b <;> rfl)]
      dsimp only [loop, Bind.bind, Pure.pure, Id.run]
      cases (forIn (List.range' 1 budget 1) ((none : Option (Rec.Outcome Bool)), ()) step).1 <;> rfl
  have hLoopMono : refines (loop less) (loop more) := by
    intro value hit
    dsimp only [loop] at hit ⊢
    cases hFor : (forIn (List.range' 1 less 1) ((none : Option (Rec.Outcome Bool)), ()) step).run.1 with
    | none => rw [hFor] at hit; cases hit
    | some r =>
      rw [hFor] at hit
      have hList : List.range' 1 more 1 = List.range' 1 less 1 ++ List.range' (1 + 1 * less) (more - less) 1 := by
        rw [List.range'_append, Nat.add_sub_cancel' le]
      rw [hList, (forInEarlyExit step hStepValid _).1 _ hFor]
      exact hit
  intro result yielded
  rw [hSubtypeEq less] at yielded
  rw [hSubtypeEq more]
  cases hUpper : upper.value with
  | TBot =>
    rw [hUpper] at yielded
    dsimp only at yielded ⊢
    cases hLessNb : CompilerTyp.noBottom self less &&
        CompilerTyp.noBottomBounds context (λ typ => CompilerTyp.noBottom typ less) with
    | true =>
      rw [hLessNb] at yielded
      simp only [↓reduceIte] at yielded
      rw [Bool.and_eq_true] at hLessNb
      have hMoreNb : (CompilerTyp.noBottom self more &&
          CompilerTyp.noBottomBounds context (λ typ => CompilerTyp.noBottom typ more)) = true := by
        rw [Bool.and_eq_true]
        exact ⟨noBottomMonotone le hLessNb.1, noBottomBoundsMono (λ _ h => noBottomMonotone le h) hLessNb.2⟩
      rw [hMoreNb]
      exact yielded
    | false =>
      rw [hLessNb] at yielded
      simp only [Bool.false_eq_true, ↓reduceIte] at yielded
      cases hMoreNb : CompilerTyp.noBottom self more &&
          CompilerTyp.noBottomBounds context (λ typ => CompilerTyp.noBottom typ more) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact hLoopMono result yielded
      | true =>
        simp only [↓reduceIte]
        cases result with
        | false => rfl
        | true =>
          dsimp only [loop] at yielded
          cases hFor : (forIn (List.range' 1 less 1) ((none : Option (Rec.Outcome Bool)), ()) step).run.1 with
          | none => rw [hFor] at yielded; cases yielded
          | some r =>
            rw [hFor] at yielded
            dsimp only at yielded
            subst r
            obtain ⟨attempt, _, hHit⟩ := (forInEarlyExit step hStepValid _).2 hFor
            rcases hStepClassify attempt (none, ()) with ⟨accepted, hSub, hDone⟩ | hFalse | hYield
            · rw [hDone] at hHit
              have hAcc : accepted.down = true :=
                Rec.Outcome.yield.inj (Option.some.inj (Prod.mk.inj (ForInStep.done.inj hHit)).1)
              cases accepted with
              | up acc =>
                dsimp only at hAcc
                subst hAcc
                rw [Bool.and_eq_true] at hMoreNb
                have hSelfSafe := noBottomSafe hMoreNb.1
                have hCtxSafe := noBottomBoundsSafe hMoreNb.2
                have hUpperNb : nonBot upper = false := by
                  rcases upper with ⟨_, val, _⟩
                  dsimp only at hUpper
                  rw [hUpper]
                  simp [nonBot]
                exact ((noBotSound attempt).subtypeWith hCtxSafe hCtxSafe hSelfSafe.1 hSelfSafe.2
                  (.inl hUpper) hUpperNb hSub).elim
            · rw [hFalse] at hHit
              cases Rec.Outcome.yield.inj (Option.some.inj (Prod.mk.inj (ForInStep.done.inj hHit)).1)
            · rw [hYield] at hHit; cases hHit
  | _ =>
    rw [hUpper] at yielded
    exact hLoopMono result yielded

/-- Structural monotonicity of `quoteType.visit` given monotone `follow` and `validate` callbacks. -/
private theorem quoteTypeVisitMonotone
    {imports avoiding follow₁ follow₂ validate₁ validate₂ P l}
    (followRef : ∀ (self : CompilerTyp) (imports : Option ExeBindings) (context : NatBindings CompilerTyp)
      (target : Nat) (names : Nat → Nat) (targetCaptures : NatBindings CompilerTyp),
      refines (follow₁ self imports context target names targetCaptures)
        (follow₂ self imports context target names targetCaptures))
    (validateRef : ∀ {target} (value : Typ target) (context targetCaptures : NatBindings CompilerTyp)
      (covariant : Bool),
      refines (validate₁ value context targetCaptures covariant)
        (validate₂ value context targetCaptures covariant))
    (node : Pre.AST P l) (get : ∀ (index : P.I.Index), P.I.getTRef index) (encoding : P.I = .Serial)
    (captured context : NatBindings CompilerTyp) (target : Nat) (names : Nat → Nat)
    (targetCaptures : NatBindings CompilerTyp) (covariant : Bool) :
    refines
      (quoteType.visit imports avoiding less follow₁ validate₁ node get encoding captured context target names
        targetCaptures covariant)
      (quoteType.visit imports avoiding more follow₂ validate₂ node get encoding captured context target names
        targetCaptures covariant) := by
  match node with
  | .TTop
  | .TBot
  | .TLit => exact refinesRefl
  | .TAnd left right =>
    unfold quoteType.visit
    exact refinesWithResult
      (quoteTypeVisitMonotone followRef validateRef left get encoding captured context target names
        targetCaptures covariant)
      (λ _ =>
        refinesWithResult
          (quoteTypeVisitMonotone followRef validateRef right get encoding captured context target names
            targetCaptures covariant)
          (λ _ => validateRef _ context targetCaptures covariant))
  | .TOr left right =>
    unfold quoteType.visit
    exact refinesWithResult
      (quoteTypeVisitMonotone followRef validateRef left get encoding captured context target names
        targetCaptures covariant)
      (λ _ =>
        refinesMap
          (quoteTypeVisitMonotone followRef validateRef right get encoding captured context target names
            targetCaptures covariant))
  | .TOnlyMember lower upper =>
    unfold quoteType.visit
    exact refinesWithResult
      (quoteTypeVisitMonotone followRef validateRef lower get encoding captured context target names
        targetCaptures (!covariant))
      (λ _ =>
        refinesWithResult
          (quoteTypeVisitMonotone followRef validateRef upper get encoding captured context target names
            targetCaptures covariant)
          (λ _ => validateRef _ context targetCaptures covariant))
  | .TFn input (.mk body) =>
    unfold quoteType.visit
    exact refinesWithResult
      (quoteTypeVisitMonotone followRef validateRef input get encoding captured context target names
        targetCaptures (!covariant))
      (λ _ =>
        refinesMap
          (quoteTypeVisitMonotone followRef validateRef (body (get _)) get encoding _ _ (target + 1) _ _ covariant))
  | .TOnlySelection (.val (.onlyTypeDef typ)) =>
    unfold quoteType.visit
    exact quoteTypeVisitMonotone followRef validateRef typ get encoding captured context target names
      targetCaptures covariant
  | .TOnlySelection (.ref _ under) =>
    unfold quoteType.visit
    dsimp only
    cases captured (encoding ▸ under.sourceIndex).down with
    | some typ =>
      dsimp only
      have hQuoteBounds (interval : CompilerTyp.MemberInterval) :
          refines
            (if (avoiding == some (encoding ▸ under.sourceIndex).down) then
              follow₁ (if covariant then interval.2 else interval.1) none context target names targetCaptures
            else
              (CompilerTyp.combine false (interval.1.subtype interval.2 context less)
                (λ _ => interval.2.subtype interval.1 context less)).flatMap (λ accepted =>
                  if accepted then follow₁ interval.2 none context target names targetCaptures else .yield none))
            (if (avoiding == some (encoding ▸ under.sourceIndex).down) then
              follow₂ (if covariant then interval.2 else interval.1) none context target names targetCaptures
            else
              (CompilerTyp.combine false (interval.1.subtype interval.2 context more)
                (λ _ => interval.2.subtype interval.1 context more)).flatMap (λ accepted =>
                  if accepted then follow₂ interval.2 none context target names targetCaptures else .yield none)) := by
        split
        · exact followRef _ none context target names targetCaptures
        · exact refinesFlatMap
            (refinesCombine eq_of_beq false (subtypeMonotone le interval.1 interval.2 context)
              (subtypeMonotone le interval.2 interval.1 context))
            (λ accepted => by
              cases accepted with
              | false => exact refinesRefl
              | true => exact followRef interval.2 none context target names targetCaptures)
      cases (if (avoiding == some (encoding ▸ under.sourceIndex).down) then none else CompilerTyp.declaredMember typ) with
      | some interval => exact hQuoteBounds interval
      | none =>
        exact refinesWithResult ((mutualSearchMonotone less).memberBounds le typ context context) hQuoteBounds
    | none =>
      dsimp only
      cases imports with
      | some bindings =>
        dsimp only
        cases bindings (encoding ▸ under.sourceIndex).down with
        | none => exact refinesRefl
        | some value => exact followRef _ (some value.captured) context target names targetCaptures
      | none =>
        dsimp only
        cases context (encoding ▸ under.sourceIndex).down with
        | none => exact refinesRefl
        | some typ =>
          dsimp only
          cases (CompilerTyp.declaredMember typ).isSome with
          | true => exact refinesRefl
          | false =>
            exact refinesWithResult ((mutualSearchMonotone less).memberBounds le typ context context) (λ _ => refinesRefl)
  | .TOnlySelection (.val (.lit _))
  | .TOnlySelection (.val (.fn _ _))
  | .TOnlySelection (.val (.fnPrimitive _ _))
  | .lit _
  | .onlyTypeDef _
  | .fn _ _
  | .fnPrimitive _ _
  | .val _
  | .ref _ _
  | .pure _
  | .apply _ _ => exact refinesRefl

/-- Fuel monotonicity of `AST.quoteType`. -/
private theorem quoteTypeMonotone (self : CompilerTyp)
    (imports : Option ExeBindings) (context : NatBindings CompilerTyp) (target : Nat) (names : Nat → Nat)
    (targetCaptures : NatBindings CompilerTyp) (avoiding : Option Nat := none) :
    refines (quoteType self imports context target names targetCaptures less avoiding)
      (quoteType self imports context target names targetCaptures more avoiding) := by
  induction less generalizing self imports context target names targetCaptures more avoiding with
  | zero => intro _ yielded; cases yielded
  | succ less ih =>
    cases more with
    | zero => omega
    | succ more =>
      have hLe : less ≤ more := Nat.le_of_succ_le_succ le
      unfold quoteType
      exact quoteTypeVisitMonotone hLe
        (λ s imp ctx tgt nms tcap => ih hLe s imp ctx tgt nms tcap none)
        (λ val ctx tcap cov => by
          dsimp only
          cases (avoiding.isNone || cov) with
          | true => exact refinesRefl
          | false =>
            exact refinesWithResult ((mutualSearchMonotone less).memberBounds hLe ⟨_, val, tcap⟩ ctx ctx)
              (λ (lower, upper) => refinesMap (subtypeMonotone hLe lower upper ctx)))
        self.value (λ _ => .only) rfl self.captured context target names targetCaptures true

/-- Fuel monotonicity of `AST.resolveType`. -/
private theorem resolveTypeMonotone (self : Typ n) (bindings : CompilerBindings) :
    refines (resolveType self bindings less) (resolveType self bindings more) :=
  quoteTypeMonotone le _ (some bindings.runtime) bindings.types n id .empty

/-- Fuel monotonicity of `AST.infer`. -/
private theorem inferMonotone (self : Trm m) (bindings : CompilerBindings) :
    refines (self.infer bindings less) (self.infer bindings more) := by
  induction less generalizing m self bindings more with
  | zero => intro _ yielded; cases yielded
  | succ less ih =>
    cases more with
    | zero => omega
    | succ more =>
      have hLe : less ≤ more := Nat.le_of_succ_le_succ le
      unfold AST.infer
      cases self with
      | pure source =>
        cases source with
        | val value =>
          cases value with
          | lit _ => exact refinesRefl
          | onlyTypeDef typ => exact refinesMap (resolveTypeMonotone le typ bindings)
          | fn input body =>
            exact refinesWithResult (resolveTypeMonotone le input bindings) (λ _ =>
              refinesWithResult (ih hLe (body.apply .only) _) (λ output =>
                refinesMap (quoteTypeMonotone le output none _ (m + 1) id .empty)))
          | fnPrimitive output _ => exact refinesMap (resolveTypeMonotone le (output.apply .only) _)
        | ref _ under =>
          dsimp only
          refine refinesWithResult ?_ (λ typ => refinesMap (quoteTypeMonotone le typ none bindings.types m id .empty))
          cases bindings under.sourceIndex.down with
          | none => exact refinesRefl
          | some entry =>
            cases entry with
            | inl _ => exact refinesRefl
            | inr value => exact ih hLe value.value.asTrm value.captured
      | apply fn arg =>
        exact refinesWithResult (ih hLe fn bindings) (λ fnType =>
          refinesWithResult (ih hLe arg bindings) (λ argType =>
            refinesMap ((mutualSearchMonotone less).applyFnType hLe fnType bindings.types bindings.types
              _ _ (λ input output =>
                refinesFlatMap (subtypeMonotone hLe argType input bindings.types) (λ accepted => by
                  cases accepted with
                  | false => exact refinesRefl
                  | true =>
                    exact refinesFlatMap (subtypeMonotone hLe argType ⟨m, .TBot, .empty⟩ bindings.types)
                      (λ isBot => by
                        cases isBot with
                        | true => exact refinesRefl
                        | false => exact quoteTypeMonotone le _ none bindings.types m id .empty _)))
              lattice .TBot)))

/-- Fuel monotonicity of primitive result validation. -/
private theorem validatePrimitiveMonotone (output : Binder n .typ)
    (op : (input : String) → Val n) (repr : String) (captured : ExeBindings) :
    refines (validatePrimitive output op repr captured less) (validatePrimitive output op repr captured more) := by
  unfold validatePrimitive
  exact refinesWithResult (resolveTypeMonotone le (output.apply .only) _) (λ _ =>
    refinesWithResult (inferMonotone le (op repr).asTrm _) (λ actual =>
      refinesMap (subtypeMonotone le actual _ .empty)))

/-- Fuel monotonicity of `evalCBV` in both its validation budget and evaluation fuel. -/
private theorem evalCBVMonotone {valLess valMore} (valLe : valLess ≤ valMore)
    (self : Trm m) (bindings : ExeBindings) :
    refines (evalCBV self bindings valLess less) (evalCBV self bindings valMore more) := by
  induction less generalizing m self bindings more with
  | zero => intro _ yielded; cases yielded
  | succ less ih =>
    cases more with
    | zero => omega
    | succ more =>
      have hLe : less ≤ more := Nat.le_of_succ_le_succ le
      unfold evalCBV
      cases self with
      | pure source => cases source <;> exact refinesRefl
      | apply fn arg =>
        exact refinesFlatMap (ih hLe fn bindings) (λ fnRes => by
          cases fnRes with
          | none => exact refinesRefl
          | some fnRet =>
            cases fnRet with
            | corrupted _ => exact refinesRefl
            | some callee =>
              exact refinesFlatMap (ih hLe arg bindings) (λ argRes => by
                cases argRes with
                | none => exact refinesRefl
                | some argRet =>
                  cases argRet with
                  | corrupted _ => exact refinesRefl
                  | some argument =>
                    dsimp only [prepareCall]
                    cases callee with
                    | mk _ calleeVal calleeCap =>
                      cases calleeVal with
                      | fn _ body => exact ih hLe (body.apply .only) _
                      | fnPrimitive output op =>
                        cases argument.value with
                        | lit repr => exact refinesMap (validatePrimitiveMonotone valLe output op repr calleeCap)
                        | _ => exact refinesRefl
                      | _ => exact refinesRefl))

/-- `evalValue` is monotone in both validation budget and evaluation fuel. -/
private theorem evalValueMonotone {valLess valMore} (valLe : valLess ≤ valMore)
    (self : Trm m) (bindings : ExeBindings) (typed : hasSomeType self bindings) :
    refines (evalValue self bindings valLess typed less) (evalValue self bindings valMore typed more) := by
  intro result yielded
  have hLess := evalValueErases (validationFuel := valLess) (fuel := less) typed
  rw [yielded] at hLess
  have hMore := evalValueErases (validationFuel := valMore) (fuel := more) typed
  have hEval := evalCBVMonotone le valLe self bindings (some (result.map Subtype.val)) hLess.symm
  rw [hEval] at hMore
  cases hVal : evalValue self bindings valMore typed more with
  | outOfFuel => rw [hVal] at hMore; cases hMore
  | yield result' =>
    rw [hVal] at hMore
    have hEq := Option.some.inj (Rec.Outcome.yield.inj hMore)
    cases result with
    | corrupted reason =>
      cases result' with
      | corrupted reason' =>
        cases hEq
        rfl
      | some _ => cases hEq
    | some val =>
      cases result' with
      | corrupted _ => cases hEq
      | some val' =>
        have hSub : val' = val := Subtype.ext (Return.some.inj hEq)
        rw [hSub]

end

end CertifiedByInfer

variable {n}

/-- Evaluate a successfully inferred term and carry its typing through each CBV step. -/
def eval_certified (self : Trm n) (bindings : ExeBindings := .empty) {inferFuel typ}
    (hInfer : self.infer bindings inferFuel = .yield (some typ)) : CertifiedByInfer.Result typ := λ fuel =>
  let hTyped := CertifiedByInfer.inferSound hInfer
  (CertifiedByInfer.evalValue self bindings (max inferFuel fuel) ⟨.closure .empty typ, hTyped⟩ fuel).map (·.map (λ result =>
    ⟨result.val, result.property hTyped⟩))

variable {inferFuel fuel typ} {self : Trm n} {bindings : ExeBindings}
  (hInfer : self.infer bindings inferFuel = .yield (some typ))

theorem eval_certified_monotone :
    (self.eval_certified bindings hInfer).Monotone := λ less more result le yielded =>
  CertifiedByInfer.refinesMap
    (CertifiedByInfer.evalValueMonotone le (by omega : max inferFuel less ≤ max inferFuel more)
      self bindings ⟨.closure .empty typ, CertifiedByInfer.inferSound hInfer⟩)
    result yielded

theorem eval_certified_erases :
    (self.eval_certified bindings hInfer fuel).map (λ result => some (result.map Subtype.val)) =
      CertifiedByInfer.evalCBV self bindings (max inferFuel fuel) fuel := by
  rw [← CertifiedByInfer.evalValueErases ⟨.closure .empty typ, CertifiedByInfer.inferSound hInfer⟩]
  simp only [eval_certified]
  cases CertifiedByInfer.evalValue self bindings (max inferFuel fuel)
      ⟨.closure .empty typ, CertifiedByInfer.inferSound hInfer⟩ fuel with
  | outOfFuel => rfl
  | yield result => cases result <;> rfl

end Lp2lc.Active.SysDDiamond.AST
