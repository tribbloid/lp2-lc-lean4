import Batteries.Tactic.OpenPrivate

import «Lp2lc».Active.SysDDiamond.Serial.Infer

namespace Lp2lc.Active.SysDDiamond.AST

open Lp2lc.Active.Util

open private withResult andThen lattice mergeResults reference
  CompilerTyp.bindingIndex CompilerTyp.scopeIndex CompilerTyp.freshIndex CompilerTyp.memberAlias CompilerTyp.instantiate CompilerTyp.combine
  CompilerTyp.isBottomInterval CompilerTyp.declaredMember CompilerTyp.mergeTypes CompilerTyp.without
  CompilerTyp.exactMember CompilerTyp.Subtyping CompilerTyp.MemberInterval
  CompilerTyp.viaBounds CompilerTyp.viaBounds.emit CompilerTyp.project CompilerTyp.memberBounds
  CompilerTyp.withSelection CompilerTyp.applyFnType CompilerTyp.splitLattice CompilerTyp.subtypeWith
  CompilerTyp.noBottomBounds CompilerTyp.noBottom CompilerTyp.noBottom.visit
  quoteType quoteType.visit captureAliases resolveType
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

/-- An index is active in a closure when shadowed by `captured` or bound in `runtime` or `context`. -/
def closureActive (runtime : ExeBindings) (context : NatBindings SemTyp)
    (captured : NatBindings CompilerTyp) (index : Nat) : Prop :=
  match captured index with
  | some _ => True
  | none => runtime index ≠ none ∨ context index ≠ none

/-- Every selection inside `typ` targets either a type definition or an index allowed by `active`. -/
inductive typScoped : (active : (index : Nat) → Prop) → {n : Nat} → (typ : Typ n) → Prop where
  | top {active n} : typScoped active (.TTop : Typ n)
  | bot {active n} : typScoped active (.TBot : Typ n)
  | lit {active n} : typScoped active (.TLit : Typ n)
  | and {active n left right} (leftScoped : typScoped active left) (rightScoped : typScoped active right) :
      typScoped active (.TAnd left right : Typ n)
  | or {active n left right} (leftScoped : typScoped active left) (rightScoped : typScoped active right) :
      typScoped active (.TOr left right : Typ n)
  | member {active n lower upper} (lowerScoped : typScoped active lower) (upperScoped : typScoped active upper) :
      typScoped active (.TOnlyMember lower upper : Typ n)
  | fn {active n input output}
      (inputScoped : typScoped active input)
      (outputScoped : typScoped (λ index => index = n + 1 ∨ active index) (output.apply .only)) :
      typScoped active (.TFn input output : Typ n)
  | selDef {active n body} (bodyScoped : typScoped active body) :
      typScoped active (.TOnlySelection (.val (.onlyTypeDef body)) : Typ n)
  | selRef {active n} {source : Parameters} {carrier} {under : source.Under (SerialParams n)}
      (allowed : active under.sourceIndex.down) :
      typScoped active (.TOnlySelection (.ref carrier under))

/-- Every entry in `captured` is an exact member whose alias is scoped under `runtime` and `context`. -/
inductive capScoped (runtime : ExeBindings) (context : NatBindings SemTyp) :
    (captured : NatBindings CompilerTyp) → Prop where
  | empty : capScoped runtime context .empty
  | set {captured index m captured' body}
      (previous : capScoped runtime context captured)
      (entryCap : capScoped runtime context captured')
      (entryTyp : typScoped (closureActive runtime context captured') body) :
      capScoped runtime context (captured.set index ⟨m, .TOnlyMember body body, captured'⟩)

/-- Every closure inside `typ` has exact scoped captures and only selects active slots. -/
def semScoped (context : NatBindings SemTyp) (typ : SemTyp) : Prop :=
  match typ with
  | .closure runtime compiled =>
    capScoped runtime context compiled.captured ∧
      typScoped (closureActive runtime context compiled.captured) compiled.value
  | .meet left right
  | .join left right => semScoped context left ∧ semScoped context right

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
  | sub_refl_sel_val {context runtime runtime' n m captured captured' left right}
      (leftNotMem : ∀ (body : Typ n), left ≠ .onlyTypeDef body)
      (rightNotMem : ∀ (body : Typ m), right ≠ .onlyTypeDef body) :
      Sub context (selection ⟨runtime, n, .val left, captured⟩)
        (selection ⟨runtime', m, .val right, captured'⟩)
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
  | runtime {context leftIndex rightIndex left right value}
      (leftFound : left leftIndex = some value) (rightFound : right rightIndex = some value) :
      SameBinding context leftIndex rightIndex left right
  | unbound {context index left right}
      (leftUnbound : left index = none) (rightUnbound : right index = none)
      (noContext : context index = none) :
      SameBinding context index index left right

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
      (found : runtime index = some value) (typed : HasType value.captured .empty value.value.asTrm typ)
      (closed : semScoped .empty typ) :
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
      (closed : semScoped .empty argType)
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
  | typing_mem {runtime context n} (typ : Typ n)
      (inScope : typScoped (closureActive runtime context .empty) typ) :
      HasType runtime context (Val.asTrm (.onlyTypeDef typ)) (.closure runtime (uncaptured (.TOnlyMember typ typ)))
  | typing_fn {runtime context n input body} {output : Binder n .typ}
      (inputScoped : typScoped (closureActive runtime context .empty) input)
      (outputScoped : typScoped (λ index => index = n + 1 ∨ closureActive runtime context .empty index)
        (output.apply .only))
      (bodyTyped : HasType (runtime.without (n + 1))
        (context.set (n + 1) (.closure runtime (uncaptured input)))
        (body.apply .only) (.closure (runtime.without (n + 1)) (uncaptured (output.apply .only)))) :
      HasType runtime context (Val.asTrm (.fn input body)) (.closure runtime (uncaptured (.TFn input output)))
  | typing_primitive {runtime context n} (output : Binder n .typ) (op : (repr : String) → Val n)
      (outputScoped : typScoped (λ index => index = n + 1 ∨ closureActive runtime context .empty index)
        (output.apply .only)) :
      HasType runtime context (Val.asTrm (.fnPrimitive output op)) (.closure runtime (uncaptured (.TFn .TLit output)))
  | typing_var {runtime context n typ} {source : Parameters} {carrier} {under : source.Under (SerialParams n)}
      (noRuntime : runtime under.sourceIndex.down = none) (found : context under.sourceIndex.down = some typ) :
      HasType runtime context (.pure (.ref carrier under)) typ
  | typing_runtime {runtime context n value typ} {source : Parameters} {carrier} {under : source.Under (SerialParams n)}
      (found : runtime under.sourceIndex.down = some value)
      (typed : HasType value.captured .empty value.value.asTrm typ)
      (closed : semScoped .empty typ) :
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

/-- Partial renaming from source lexical slots to target slots. -/
private abbrev SlotMap := (index : Nat) → Option Nat

/-- Predicate restricting which uncaptured lexical keys may appear. -/
private abbrev KeyPred := (index : Nat) → Prop

/-- Count the depth of the part of the syntax traversed when stripping a type. -/
private def stripDepth {P label} (node : Pre.AST P label)
    (carrier : ∀ (index : P.I.Index), P.I.getTRef index) : Nat :=
  match node with
  | .TAnd left right => max (stripDepth left carrier) (stripDepth right carrier) + 1
  | .TOr left right => max (stripDepth left carrier) (stripDepth right carrier) + 1
  | .TOnlyMember lower upper => max (stripDepth lower carrier) (stripDepth upper carrier) + 1
  | .TFn input (.mk output) =>
    max (stripDepth input carrier) (stripDepth (output (carrier P.Next.index)) carrier) + 1
  | .TOnlySelection (.val (.onlyTypeDef body)) => stripDepth body carrier + 1
  | _ => 0
termination_by structural node

/-- Lookups respect the map's scope bound and descend into a smaller capture map. -/
private theorem lookupLimits {entries index entry}
    (found : (entries : NatBindings CompilerTyp) index = some entry) :
    index ≤ CompilerTyp.bindingIndex entries ∧ CompilerTyp.scopeIndex entry ≤ CompilerTyp.bindingIndex entries ∧
      sizeOf entry.captured < sizeOf entries := by
  induction entries with
  | empty => cases found
  | set previous key value ih =>
    change (if key = index then some value else previous index) = some entry at found
    rw [CompilerTyp.bindingIndex]
    by_cases same : key = index
    · subst index
      simp only [ite_true] at found
      cases Option.some.inj found
      constructor
      · omega
      constructor
      · omega
      · cases entry
        simp only [NatBindings.set.sizeOf_spec, Closure.mk.sizeOf_spec]
        omega
    · rw [ite_eq_right same] at found
      obtain ⟨boundedKey, boundedType, smaller⟩ := ih found
      simp only [NatBindings.set.sizeOf_spec]
      omega

/-- Rebuild a selected reference, approximating an unavailable selection in the given direction. -/
private def stripRef (up : Bool) (slot : Option Nat) (target : Nat) : Typ target :=
  ((slot.bind (reference target)).map .TOnlySelection).getD (if up then .TTop else .TBot)

/-- Assign one lexical slot while retaining every other slot. -/
private def withSlot (names : SlotMap) (source slot index : Nat) : Option Nat :=
  if index = source then some slot else names index

/-- Unfold exact captures and keep selections only at the renamed hypothetical and lexical slots. -/
private def stripTyp (up : Bool) (names : SlotMap) (target : Nat)
    (locals : SlotMap) (self : CompilerTyp) : Typ target :=
  match self with
  | ⟨_, .TTop, _⟩ => .TTop
  | ⟨_, .TBot, _⟩ => .TBot
  | ⟨_, .TLit, _⟩ => .TLit
  | ⟨n, .TAnd left right, captures⟩ =>
    .TAnd (stripTyp up names target locals ⟨n, left, captures⟩) (stripTyp up names target locals ⟨n, right, captures⟩)
  | ⟨n, .TOr left right, captures⟩ =>
    .TOr (stripTyp up names target locals ⟨n, left, captures⟩) (stripTyp up names target locals ⟨n, right, captures⟩)
  | ⟨n, .TOnlyMember lower upper, captures⟩ =>
    .TOnlyMember (stripTyp (!up) names target locals ⟨n, lower, captures⟩)
      (stripTyp up names target locals ⟨n, upper, captures⟩)
  | ⟨n, .TFn input (.mk body), captures⟩ =>
    .TFn (stripTyp (!up) names target locals ⟨n, input, captures⟩)
      (.mk (λ _ => stripTyp up names (target + 1) (withSlot locals (n + 1) (target + 1))
        ⟨n + 1, body .only, captures⟩))
  | ⟨n, .TOnlySelection (.val (.onlyTypeDef body)), captures⟩ =>
    stripTyp up names target locals ⟨n, body, captures⟩
  | ⟨_, .TOnlySelection (.ref _ under), captures⟩ =>
    let index := under.sourceIndex.down
    match locals index with
    | some slot => stripRef up (some slot) target
    | none =>
      match _found : captures index with
      | some ⟨m, .TOnlyMember _ upper, captured⟩ =>
        stripTyp up names target (λ _ => none) ⟨m, upper, captured⟩
      | _ => stripRef up (names index) target
  | ⟨_, .TOnlySelection (.val _), _⟩ => stripRef up none target
termination_by (sizeOf self.captured, stripDepth self.value (λ _ => .only))
decreasing_by
  all_goals first
  | apply Prod.Lex.right
    simp only [stripDepth]
    omega
  | apply Prod.Lex.left
    exact (lookupLimits _found).2.2

/-- A serial reference points at or below the current lexical index. -/
private theorem underIndexLe {base : Parameters} {target} (under : base.Under target) (serial : target.I = .Serial) :
    (serial ▸ under.sourceIndex).down ≤ (serial ▸ target.index).down := by
  induction under with
  | same => exact Nat.le_refl _
  | @lower scope previous ih =>
    have smaller := ih serial
    exact Nat.le_trans smaller (by
      cases scope with
      | mk bytes encoding index =>
        change encoding = .Serial at serial
        cases serial
        exact Nat.le_succ _)

/-- Reconstructing an in-scope serial slot yields a reference to that slot. -/
private theorem referenceFound {target index} (available : index ≤ target) :
    ∃ (under : (SerialParams index).Under (SerialParams target)),
      reference target index = some (.ref (P' := SerialParams index) .only under) ∧
        under.sourceIndex.down = index := by
  induction target with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero available
    exact ⟨.same, rfl, rfl⟩
  | succ target ih =>
    by_cases same : index = target + 1
    · subst index
      rw [reference]
      simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨.same, rfl, rfl⟩
    · have smaller : index ≤ target := by omega
      obtain ⟨under, found, slot⟩ := ih smaller
      refine ⟨.lower under, ?_, slot⟩
      rw [reference, ite_eq_right (λ hit => same (eq_of_beq hit)), found]

/-- A stripped type's lexical scope and the aliases installed by opening its enclosing binders. -/
private structure StripScope where
  target : Nat
  names : SlotMap
  locals : SlotMap
  aliases : NatBindings (ULift.{2} Nat)

/-- Open one stripped binder using a semantic name for its new local slot. -/
private def StripScope.under (scope : StripScope) (source fresh : Nat) : StripScope :=
  ⟨scope.target + 1, scope.names, withSlot scope.locals source (scope.target + 1),
    scope.aliases.set (scope.target + 1) ⟨fresh⟩⟩

/-- Represent renamed slots by the compiler's exact member aliases. -/
private def aliasCaptures (aliases : NatBindings (ULift.{2} Nat)) : NatBindings CompilerTyp :=
  match aliases with
  | .empty => .empty
  | .set previous index entry => (aliasCaptures previous).set index (CompilerTyp.memberAlias entry.down)

/-- A capture lookup finds precisely the member alias for the corresponding renamed slot. -/
private theorem aliasCapturesGet (aliases : NatBindings (ULift.{2} Nat)) (index : Nat) :
    aliasCaptures aliases index = ((aliases index).map ULift.down).map CompilerTyp.memberAlias := by
  induction aliases with
  | empty => rfl
  | set previous key entry ih =>
    simp only [aliasCaptures, NatBindings.get]
    split <;> first | rfl | exact ih

/-- Interpret a stripped type with the aliases of its open binders. -/
private abbrev stripped (scope : StripScope) (up : Bool) (self : CompilerTyp) : SemTyp :=
  .closure .empty ⟨scope.target, stripTyp up scope.names scope.target scope.locals self, aliasCaptures scope.aliases⟩

/-- State approximation in the direction selected by variance. -/
private abbrev directed (up : Bool) (ctx : NatBindings SemTyp) (left right : SemTyp) : Prop :=
  if up then Sub ctx left right else Sub ctx right left

/-- Equate a reference with its semantic slot, following an alias when one has been installed. -/
private theorem referenceAlias {ctx index slot alias captured} {source : Parameters} {carrier}
    {under : source.Under (SerialParams n)}
    (selected : under.sourceIndex.down = index)
    (found : (captured : NatBindings CompilerTyp) index = (alias : Option Nat).map CompilerTyp.memberAlias)
    (identity : alias.getD index = slot) (available : ∃ entry, ctx slot = some entry) :
    let original := selection ⟨.empty, n, .ref carrier under, captured⟩
    let named := selection ⟨.empty, slot, .ref (P' := SerialParams slot) .only .same, .empty⟩
    Sub ctx original named ∧ Sub ctx named original := by
  subst slot
  rcases available with ⟨entry, bound⟩
  cases alias with
  | none =>
    exact ⟨.sub_refl_sel selected rfl found rfl (.hypothetical rfl rfl bound),
      .sub_refl_sel rfl selected rfl found (.hypothetical rfl rfl bound)⟩
  | some slot =>
    let selectedType : Typ slot := .TOnlySelection (.ref (P' := SerialParams slot) .only .same)
    let member : MemberType := ⟨.empty, uncaptured selectedType, selectedType⟩
    have has : Has ctx ⟨.empty, n, .ref carrier under, captured⟩ member.asType := .has_cap selected .empty found
    exact ⟨.sub_sel1 has, .sub_sel2 has⟩

/-- Corresponding stripped slots are both absent or name the same hypothetical binding. -/
private inductive pairedSlots (ctx : NatBindings SemTyp) (left right : StripScope) :
    (leftSlot rightSlot : Option Nat) → Prop where
  | absent : pairedSlots ctx left right none none
  | present {leftSlot rightSlot} (leftFits : leftSlot ≤ left.target) (rightFits : rightSlot ≤ right.target)
      (identity : ((left.aliases leftSlot).getD ⟨leftSlot⟩).down = ((right.aliases rightSlot).getD ⟨rightSlot⟩).down)
      (available : ∃ entry, ctx (((right.aliases rightSlot).getD ⟨rightSlot⟩).down) = some entry) :
      pairedSlots ctx left right (some leftSlot) (some rightSlot)

/-- Extending a context with a fresh or shadowing binding keeps existing keys in its domain. -/
private theorem keyStillPresent {ctx index} (present : ∃ entry, (ctx : NatBindings SemTyp) index = some entry)
    (fresh : Nat) (input : SemTyp) : ∃ entry, (ctx.set fresh input) index = some entry := by
  by_cases same : fresh = index
  · exact ⟨input, by simp [NatBindings.get, same]⟩
  · rcases present with ⟨entry, found⟩
    exact ⟨entry, by simpa only [NatBindings.get, ite_eq_right same] using found⟩

/-- Opening both binders retains agreement for their prior lexical slots. -/
private theorem pairedSlotsUnder {ctx left right leftSlot rightSlot} (paired : pairedSlots ctx left right leftSlot rightSlot)
    (source fresh : Nat) (input : SemTyp) :
    pairedSlots (ctx.set fresh input) (left.under source fresh) (right.under source fresh) leftSlot rightSlot := by
  cases paired with
  | absent => exact .absent
  | @present l r leftFits rightFits identity available =>
    have leftOld : left.target + 1 ≠ l := by omega
    have rightOld : right.target + 1 ≠ r := by omega
    refine .present (Nat.le_succ_of_le leftFits) (Nat.le_succ_of_le rightFits) ?_ ?_
    · simpa only [StripScope.under, NatBindings.get, ite_eq_right leftOld, ite_eq_right rightOld] using identity
    · simpa only [StripScope.under, NatBindings.get, ite_eq_right rightOld] using
        keyStillPresent available fresh input

/-- The local slots added by opening two binders both select the new hypothetical binding. -/
private theorem pairedSlotsFresh (ctx : NatBindings SemTyp) (left right : StripScope) (source fresh : Nat)
    (input : SemTyp) : pairedSlots (ctx.set fresh input) (left.under source fresh) (right.under source fresh)
      (some (left.target + 1)) (some (right.target + 1)) := by
  refine .present (Nat.le_refl _) (Nat.le_refl _) ?_ ?_
  · simp [StripScope.under, NatBindings.get]
  · exact ⟨input, by simp [StripScope.under, NatBindings.get]⟩

/-- Rebuilding an available slot preserves its selection at either polarity. -/
private theorem stripRefFound {target slot value} (found : reference target slot = some value) (up : Bool) :
    stripRef up (some slot) target = .TOnlySelection value :=
  congrArg (λ built => (built.map (λ pure => (.TOnlySelection pure : Typ target))).getD
    (if up then .TTop else .TBot)) found

/-- Aligned stripped selections satisfy the approximation, including its two opaque extrema. -/
private theorem stripRefSub {ctx left right a b} (paired : pairedSlots ctx left right a b)
    (up widen : Bool) :
    directed up ctx (.closure .empty ⟨left.target, stripRef (if widen then !up else up) a left.target,
      aliasCaptures left.aliases⟩)
      (.closure .empty ⟨right.target, stripRef up b right.target, aliasCaptures right.aliases⟩) := by
  cases paired with
  | absent =>
    cases up <;> cases widen <;>
      first | exact .sub_bot _ | exact .sub_top _
  | @present l r leftFits rightFits same available =>
    obtain ⟨leftUnder, leftFound, leftSlot⟩ := referenceFound leftFits
    obtain ⟨rightUnder, rightFound, rightSlot⟩ := referenceFound rightFits
    have fromLeft := referenceAlias (source := SerialParams l) (carrier := .only) leftSlot (aliasCapturesGet left.aliases l) (by simpa only [Option.getD_map] using same) available
    have fromRight := referenceAlias (source := SerialParams r) (carrier := .only) rightSlot (aliasCapturesGet right.aliases r) (by simp [Option.getD_map]) available
    rw [stripRefFound leftFound, stripRefFound rightFound]
    cases up
    · exact .sub_trans fromRight.1 fromLeft.2
    · exact .sub_trans fromLeft.1 fromRight.2

/-- Structural approximation of intersections. -/
private theorem directedAnd {up ctx left₁ left₂ right₁ right₂ leftCap rightCap}
    (first : directed up ctx (.closure .empty ⟨m, left₁, leftCap⟩) (.closure .empty ⟨n, right₁, rightCap⟩))
    (second : directed up ctx (.closure .empty ⟨m, left₂, leftCap⟩) (.closure .empty ⟨n, right₂, rightCap⟩)) :
    directed up ctx (.closure .empty ⟨m, .TAnd left₁ left₂, leftCap⟩) (.closure .empty ⟨n, .TAnd right₁ right₂, rightCap⟩) := by
  cases up <;>
    exact .sub_trans .sub_and_open (.sub_trans (.sub_and2 (.sub_and11 first) (.sub_and12 second)) .sub_and_close)

/-- Structural approximation of unions. -/
private theorem directedOr {up ctx left₁ left₂ right₁ right₂ leftCap rightCap}
    (first : directed up ctx (.closure .empty ⟨m, left₁, leftCap⟩) (.closure .empty ⟨n, right₁, rightCap⟩))
    (second : directed up ctx (.closure .empty ⟨m, left₂, leftCap⟩) (.closure .empty ⟨n, right₂, rightCap⟩)) :
    directed up ctx (.closure .empty ⟨m, .TOr left₁ left₂, leftCap⟩) (.closure .empty ⟨n, .TOr right₁ right₂, rightCap⟩) := by
  cases up <;>
    exact .sub_trans .sub_or_open (.sub_trans (.sub_or1 (.sub_or21 first) (.sub_or22 second)) .sub_or_close)

/-- Structural approximation of member bounds with a contravariant lower bound. -/
private theorem directedMember {up ctx} {left right : MemberType}
    (lower : directed (!up) ctx left.lowerType right.lowerType)
    (upper : directed up ctx left.upperType right.upperType) : directed up ctx left.asType right.asType := by
  cases up <;> exact .sub_mem lower upper

/-- Structural approximation of functions with a contravariant domain. -/
private theorem directedFunction {up ctx} {left right : FunctionType} (domain : directed (!up) ctx left.inputType right.inputType)
    (body : ∀ (fresh : Nat), directed up (ctx.set fresh (if up then right.inputType else left.inputType))
      (left.openOutput fresh) (right.openOutput fresh)) : directed up ctx left.asType right.asType := by
  cases up <;> exact .sub_all [] domain (λ fresh _available _left _right => body fresh)

/-- Package the stripped input and binder of one function in their shared lexical scope. -/
private def stripFunction (scope : StripScope) (up : Bool) (input : CompilerTyp)
    (body : Typ (input.n + 1)) : FunctionType :=
  ⟨.empty, ⟨scope.target, stripTyp (!up) scope.names scope.target scope.locals input, aliasCaptures scope.aliases⟩,
    .mk (λ _ => stripTyp up scope.names (scope.target + 1) (withSlot scope.locals (input.n + 1) (scope.target + 1))
      ⟨input.n + 1, body, input.captured⟩)⟩

/-- Stripping a function strips its input contravariantly and preserves the arrow. -/
private theorem strippedFn {scope up input captures} (body : Binder n .typ) :
    stripped scope up ⟨n, .TFn input body, captures⟩ =
      (stripFunction scope up ⟨n, input, captures⟩ (body.apply .only)).asType := by
  cases body
  unfold stripped
  rw [stripTyp]
  rfl

/-- Every uncaptured reference reachable by unfolding `self` satisfies `allowed`. -/
private def uncapturedOk (allowed : KeyPred) (self : CompilerTyp) : Prop :=
  (∀ (index : Nat) (_inScope : index ≤ self.n),
    match self.captured index with
    | some ⟨_, .TOnlyMember _ _, _⟩ => True
    | _ => allowed index) ∧
  (∀ (index : Nat) (entry : CompilerTyp) (_found : self.captured index = some entry),
    uncapturedOk allowed entry)
termination_by sizeOf self.captured
decreasing_by exact (lookupLimits _found).2.2

/-- Every type vacuously satisfies `uncapturedOk (λ _ => True)`. -/
private theorem uncapturedOkTrue (self : CompilerTyp) : uncapturedOk (λ _ => True) self := by
  unfold uncapturedOk
  refine ⟨λ _ _ => by split <;> trivial, λ _ entry found => ?_⟩
  have _ : sizeOf entry.captured < sizeOf self.captured := (lookupLimits found).2.2
  exact uncapturedOkTrue entry
termination_by sizeOf self.captured

/-- Every binding stored in `context` satisfies `uncapturedOk allowed`. -/
private def contextUncapturedOk (allowed : KeyPred) (context : NatBindings CompilerTyp) : Prop :=
  ∀ (index : Nat) (entry : CompilerTyp) (_found : context index = some entry), uncapturedOk allowed entry

/-- A type whose `scopeIndex` lies strictly below `fresh` satisfies `uncapturedOk (· < fresh)`. -/
private theorem uncapturedOkBelow {fresh self} (fit : CompilerTyp.scopeIndex self < fresh) :
    uncapturedOk (λ index => index < fresh) self := by
  unfold uncapturedOk
  refine ⟨λ index inScope => ?_, λ _ entry found => ?_⟩
  · have bound : self.n ≤ CompilerTyp.scopeIndex self := by
      rcases self with ⟨idx, val, cap⟩
      rw [CompilerTyp.scopeIndex]
      exact Nat.le_max_left _ _
    split
    · trivial
    · omega
  · have limits := lookupLimits found
    have capBound : CompilerTyp.bindingIndex self.captured ≤ CompilerTyp.scopeIndex self := by
      rcases self with ⟨idx, val, cap⟩
      rw [CompilerTyp.scopeIndex]
      exact Nat.le_max_right _ _
    have _ : sizeOf entry.captured < sizeOf self.captured := limits.2.2
    exact uncapturedOkBelow (Nat.lt_of_le_of_lt (Nat.le_trans limits.2.1 capBound) fit)
termination_by sizeOf self.captured

/-- Changing only the syntactic value keeps `uncapturedOk` unchanged. -/
private theorem uncapturedOkValue {allowed} {self : CompilerTyp} {val}
    (ok : uncapturedOk allowed self) : uncapturedOk allowed { self with value := val } := by
  unfold uncapturedOk at ok ⊢
  exact ok

/-- `mergeTypes` preserves `uncapturedOk` for any predicate `allowed`. -/
private theorem uncapturedOkMergeTypes {allowed union left right}
    (leftOk : uncapturedOk allowed left) (rightOk : uncapturedOk allowed right) :
    uncapturedOk allowed (CompilerTyp.mergeTypes union left right) := by
  unfold uncapturedOk
  refine ⟨λ index inScope => ?_, λ index entry found => ?_⟩
  · change match (((.empty : NatBindings _).set 0 (CompilerTyp.exactMember left)).set 1 (CompilerTyp.exactMember right)) index with
      | some ⟨_, .TOnlyMember _ _, _⟩ => True
      | _ => allowed index
    by_cases h1 : 1 = index
    · subst index
      simp [NatBindings.get, CompilerTyp.exactMember]
    · by_cases h0 : 0 = index
      · subst index
        simp [NatBindings.get, CompilerTyp.exactMember]
      · dsimp only [CompilerTyp.mergeTypes] at inScope
        omega
  · change (((.empty : NatBindings _).set 0 (CompilerTyp.exactMember left)).set 1 (CompilerTyp.exactMember right)) index = some entry at found
    by_cases h1 : 1 = index
    · subst index
      cases Option.some.inj (by simpa only [NatBindings.get, ↓reduceIte] using found)
      exact uncapturedOkValue rightOk
    · rw [NatBindings.get, ite_eq_right h1] at found
      by_cases h0 : 0 = index
      · subst index
        cases Option.some.inj (by simpa only [NatBindings.get, ↓reduceIte] using found)
        exact uncapturedOkValue leftOk
      · rw [NatBindings.get, ite_eq_right h0] at found
        cases found

/-- The two scopes agree on locals and on all possible free references in a source fragment. -/
private structure stripAgreement (ctx : NatBindings SemTyp) (left right : StripScope)
    (source : Nat) (captures : NatBindings CompilerTyp) (allowed : KeyPred) : Prop where
  localSlots : ∀ (index : Nat), pairedSlots ctx left right (left.locals index) (right.locals index)
  freeSlots : ∀ (index : Nat) (_ok : allowed index), pairedSlots ctx left right (left.names index) (right.names index)
  reach : ∀ (index : Nat) (_inScope : index ≤ source) (_free : left.locals index = none),
    match captures index with
    | some ⟨_, .TOnlyMember _ _, _⟩ => True
    | _ => allowed index
  capturedOk : ∀ (index : Nat) (entry : CompilerTyp) (_found : captures index = some entry),
    uncapturedOk allowed entry

namespace stripAgreement
variable {ctx left right source captures allowed} (same : stripAgreement ctx left right source captures allowed)
include same

/-- A binder contributes a new local slot while all other references keep their meaning. -/
private theorem under (fresh : Nat) (input : SemTyp) :
    stripAgreement (ctx.set fresh input) (left.under (source + 1) fresh) (right.under (source + 1) fresh)
      (source + 1) captures allowed := by
  constructor
  · intro index
    by_cases atBinder : index = source + 1
    · simpa only [StripScope.under, withSlot, atBinder, ↓reduceIte] using
        pairedSlotsFresh ctx left right (source + 1) fresh input
    · simpa only [StripScope.under, withSlot, ite_eq_right atBinder] using
        pairedSlotsUnder (same.localSlots index) (source + 1) fresh input
  · intro index ok
    exact pairedSlotsUnder (same.freeSlots index ok) (source + 1) fresh input
  · intro index inScope free
    by_cases atBinder : index = source + 1
    · simp [StripScope.under, withSlot, atBinder] at free
    · simp only [StripScope.under, withSlot, ite_eq_right atBinder] at free
      exact same.reach index (by omega) free
  · exact same.capturedOk

/-- A captured type gets a fresh lexical scope and still sees the same free names. -/
private theorem capture {entry} (ok : uncapturedOk allowed entry) :
    stripAgreement ctx { left with locals := λ _ => none } { right with locals := λ _ => none }
      entry.n entry.captured allowed := by
  unfold uncapturedOk at ok
  exact ⟨λ _ => .absent, λ key keyOk => by
    have paired := same.freeSlots key keyOk
    generalize left.names key = a at paired ⊢
    generalize right.names key = b at paired ⊢
    cases paired with
    | absent => exact .absent
    | present h₁ h₂ identity available => exact .present h₁ h₂ identity available,
    λ key inScope _ => ok.1 key inScope,
    ok.2⟩

end stripAgreement

/-- Moving through an input flips both polarities in an approximation. -/
private theorem flipWiden (up widen : Bool) : (!(if widen then !up else up)) = (if widen then !(!up) else !up) := by
  cases widen <;> rfl

/-- Two rebasings of the same source agree wherever they name the same semantic bindings.
Widening additionally permits replacing an opaque bottom approximation by its top approximation. -/
private theorem stripSub {ctx left right allowed index} (value : Typ index) (captures : NatBindings CompilerTyp)
    (same : stripAgreement ctx left right index captures allowed) (up widen : Bool) :
    directed up ctx (stripped left (if widen then !up else up) ⟨index, value, captures⟩)
      (stripped right up ⟨index, value, captures⟩) :=
  match value with
  | .TTop => by simp only [stripped, stripTyp]; cases up <;> exact .sub_top _
  | .TBot => by simp only [stripped, stripTyp]; cases up <;> exact .sub_bot _
  | .TLit => by simp only [stripped, stripTyp]; cases up <;> exact .sub_lit
  | .TAnd first second => by
    have firstSub := stripSub first captures same up widen
    have secondSub := stripSub second captures same up widen
    simpa only [stripped, stripTyp] using directedAnd firstSub secondSub
  | .TOr first second => by
    have firstSub := stripSub first captures same up widen
    have secondSub := stripSub second captures same up widen
    simpa only [stripped, stripTyp] using directedOr firstSub secondSub
  | .TOnlyMember lower upper => by
    have lo := stripSub lower captures same (!up) widen
    have hi := stripSub upper captures same up widen
    let l : MemberType := ⟨.empty, ⟨left.target, stripTyp (!(if widen then !up else up)) left.names left.target
      left.locals ⟨index, lower, captures⟩, aliasCaptures left.aliases⟩,
      stripTyp (if widen then !up else up) left.names left.target left.locals ⟨index, upper, captures⟩⟩
    let r : MemberType := ⟨.empty, ⟨right.target, stripTyp (!up) right.names right.target
      right.locals ⟨index, lower, captures⟩, aliasCaptures right.aliases⟩,
      stripTyp up right.names right.target right.locals ⟨index, upper, captures⟩⟩
    have relates := directedMember (left := l) (right := r)
      (by simpa only [l, r, MemberType.lowerType, flipWiden] using lo) hi
    simpa only [stripped, stripTyp, l, r, MemberType.asType] using relates
  | .TFn input (.mk body) => by
    rw [strippedFn, strippedFn]
    apply directedFunction
    · have domain := stripSub input captures same (!up) widen
      simpa only [FunctionType.inputType, stripFunction, flipWiden] using domain
    · intro fresh
      refine stripSub (body .only) captures (same.under fresh _) up widen
  | .TOnlySelection owner => by
    cases owner with
    | val value =>
      cases value with
      | onlyTypeDef body =>
        simpa only [stripped, stripTyp] using stripSub body captures same up widen
      | lit repr =>
        simpa only [stripped, stripTyp] using stripRefSub ((.absent : pairedSlots ctx left right none none)) up widen
      | fn input body =>
        simpa only [stripped, stripTyp] using stripRefSub ((.absent : pairedSlots ctx left right none none)) up widen
      | fnPrimitive output op =>
        simpa only [stripped, stripTyp] using stripRefSub ((.absent : pairedSlots ctx left right none none)) up widen
    | ref carrier under =>
      have available := same.localSlots under.sourceIndex.down
      generalize l : left.locals under.sourceIndex.down = lSlot at available
      generalize r : right.locals under.sourceIndex.down = rSlot at available
      cases available with
      | present leftFit rightFit identity present =>
        simpa only [stripped, stripTyp, l, r] using stripRefSub (.present leftFit rightFit identity present) up widen
      | absent =>
        have keyOk := same.reach _ (underIndexLe under rfl) l
        simp only [stripped, stripTyp, l, r]
        cases found : captures.get under.sourceIndex.down with
        | none =>
          rw [found] at keyOk
          exact stripRefSub (same.freeSlots _ keyOk) up widen
        | some entry =>
          rcases entry with ⟨scope, entry, captured⟩
          cases entry
          case TOnlyMember lower upper =>
            exact stripSub upper captured (same.capture (same.capturedOk _ _ found)) up widen
          all_goals
            rw [found] at keyOk
            exact stripRefSub (same.freeSlots _ keyOk) up widen
termination_by (sizeOf captures, stripDepth value (λ _ => .only))
decreasing_by
  all_goals subst_vars
  all_goals simp_wf
  all_goals first
  | apply Prod.Lex.right
    simp only [stripDepth]
    omega
  | apply Prod.Lex.left
    exact (lookupLimits found).2.2


/-- Every visible capture from an exact capture map is an exact member. -/
private theorem exactLookup {captures index entry} (exact : ExactCapturesBindings captures)
    (found : captures index = some entry) :
    ∃ (scope : Nat) (body : Typ scope) (captured : NatBindings CompilerTyp),
      entry = ⟨scope, .TOnlyMember body body, captured⟩ ∧ ExactCapturesBindings captured := by
  induction exact with
  | empty => cases found
  | @set previous key scope captured body _ capturedExact ih =>
    by_cases same : key = index
    · exact ⟨scope, body, captured, (Option.some.inj (by simpa only [NatBindings.get, same, ↓reduceIte]
          using found)).symm, capturedExact⟩
    · exact ih (by simpa only [NatBindings.get, ite_eq_right same] using found)

/-- Opening updates matching local aliases and leaves the original capture lookup elsewhere. -/
private structure rawAgreement (ctx : NatBindings SemTyp) (scope : StripScope)
    (captures raw : NatBindings CompilerTyp) : Prop where
  ambient : ∀ (index slot : Nat) (_named : scope.names index = some slot),
    index = slot ∧ slot ≤ scope.target ∧ scope.aliases slot = none ∧ (∃ entry, ctx slot = some entry)
  localSlots : ∀ (index slot : Nat) (_local : scope.locals index = some slot),
    slot ≤ scope.target ∧ ∃ (alias : Nat), raw index = some (CompilerTyp.memberAlias alias) ∧
      scope.aliases slot = some ⟨alias⟩ ∧ (∃ entry, ctx alias = some entry)
  remaining : ∀ (index : Nat) (_free : scope.locals index = none), raw index = captures index

namespace rawAgreement
variable {ctx scope captures raw} (same : rawAgreement ctx scope captures raw)
include same

/-- Correspondence is preserved under opening one more binder on both sides. -/
private theorem under (source fresh : Nat) (input : SemTyp) :
    rawAgreement (ctx.set fresh input) (scope.under source fresh) captures (raw.set source (CompilerTyp.memberAlias fresh)) := by
  constructor
  · intro index slot named
    obtain ⟨identity, fits, absent, present⟩ := same.ambient index slot named
    exact ⟨identity, Nat.le_succ_of_le fits, by
      simpa only [StripScope.under, NatBindings.get, ite_eq_right (by omega : scope.target + 1 ≠ slot)] using absent,
      keyStillPresent present fresh input⟩
  · intro index slot localSlot
    by_cases atBinder : index = source
    · simp only [StripScope.under, withSlot, atBinder, ↓reduceIte, Option.some.injEq] at localSlot
      subst slot
      exact ⟨Nat.le_refl _, fresh, by simp [NatBindings.get, atBinder], by simp [StripScope.under, NatBindings.get],
        input, by simp [NatBindings.get]⟩
    · simp only [StripScope.under, withSlot, ite_eq_right atBinder] at localSlot
      obtain ⟨fits, alias, found, named, present⟩ := same.localSlots index slot localSlot
      exact ⟨Nat.le_succ_of_le fits, alias, by
        simpa only [NatBindings.get, ite_eq_right (Ne.symm atBinder)] using found, by
        simpa only [StripScope.under, NatBindings.get, ite_eq_right (by omega : scope.target + 1 ≠ slot)] using named,
        keyStillPresent present fresh input⟩
  · intro index free
    by_cases atBinder : index = source
    · simp [StripScope.under, withSlot, atBinder] at free
    · simp only [StripScope.under, withSlot, ite_eq_right atBinder] at free
      simpa only [NatBindings.get, ite_eq_right (Ne.symm atBinder)] using same.remaining index free

/-- Following a capture resets the local slots with the same ambient names still available. -/
private theorem capture (captured : NatBindings CompilerTyp) :
    rawAgreement ctx { scope with locals := λ _ => none } captured captured :=
  ⟨same.ambient, (λ _ _ found => by cases found), λ _ _ => rfl⟩

end rawAgreement

/-- Replace the original endpoint of a directed approximation by an equivalent selection. -/
private theorem directedVia {up ctx original selection approximation}
    (equivalent : Sub ctx original selection ∧ Sub ctx selection original)
    (sub : directed up ctx selection approximation) : directed up ctx original approximation := by
  cases up
  · exact .sub_trans sub equivalent.2
  · exact .sub_trans equivalent.1 sub

/-- An opaque or unavailable selection admits the corresponding extremal approximation. -/
private theorem opaqueApprox (ctx : NatBindings SemTyp) (up : Bool) (target : Nat) (captured : NatBindings CompilerTyp)
    (original : SemTyp) : directed up ctx original (.closure .empty ⟨target, stripRef up none target, captured⟩) := by
  cases up
  · exact .sub_bot _
  · exact .sub_top _

/-- An in-range stripped slot and an original reference agree if their aliases resolve to the same key. -/
private theorem rawRefApprox {ctx} {source : Parameters} {scope : StripScope} {carrier}
    {under : source.Under (SerialParams n)}
    {raw slot rawAlias} (up : Bool) (fits : slot ≤ scope.target)
    (oldFound : (raw : NatBindings CompilerTyp) under.sourceIndex.down = (rawAlias : Option Nat).map CompilerTyp.memberAlias)
    (identity : rawAlias.getD under.sourceIndex.down = ((scope.aliases slot).getD ⟨slot⟩).down)
    (available : ∃ entry, ctx ((scope.aliases slot).getD ⟨slot⟩).down = some entry) :
    directed up ctx (selection ⟨.empty, n, .ref carrier under, raw⟩)
      (.closure .empty ⟨scope.target, stripRef up (some slot) scope.target, aliasCaptures scope.aliases⟩) := by
  obtain ⟨newUnder, rebuilt, selected⟩ := referenceFound fits
  rw [stripRefFound rebuilt]
  have original := referenceAlias (carrier := carrier) (under := under) rfl oldFound identity available
  have mapped := referenceAlias (source := SerialParams slot) (carrier := .only) selected
    (aliasCapturesGet scope.aliases slot) (by simp [Option.getD_map]) available
  cases up
  · exact .sub_trans mapped.1 original.2
  · exact .sub_trans original.1 mapped.2

/-- A raw type is below its covariant stripping and above its contravariant stripping. -/
private theorem stripApprox {ctx scope index} (value : Typ index) (captures raw : NatBindings CompilerTyp)
    (same : rawAgreement ctx scope captures raw) (exact : ExactCapturesBindings captures) (up : Bool) :
    directed up ctx (.closure .empty ⟨index, value, raw⟩) (stripped scope up ⟨index, value, captures⟩) :=
  match value with
  | .TTop => by simp only [stripped, stripTyp]; cases up <;> exact .sub_top _
  | .TBot => by simp only [stripped, stripTyp]; cases up <;> exact .sub_bot _
  | .TLit => by simp only [stripped, stripTyp]; cases up <;> exact .sub_lit
  | .TAnd left right => by
    have first := stripApprox left captures raw same exact up
    have second := stripApprox right captures raw same exact up
    simpa only [stripped, stripTyp] using directedAnd first second
  | .TOr left right => by
    have first := stripApprox left captures raw same exact up
    have second := stripApprox right captures raw same exact up
    simpa only [stripped, stripTyp] using directedOr first second
  | .TOnlyMember lower upper => by
    have lo := stripApprox lower captures raw same exact (!up)
    have hi := stripApprox upper captures raw same exact up
    let l : MemberType := ⟨.empty, ⟨index, lower, raw⟩, upper⟩
    let r : MemberType := ⟨.empty, ⟨scope.target, stripTyp (!up) scope.names scope.target scope.locals
      ⟨index, lower, captures⟩, aliasCaptures scope.aliases⟩,
      stripTyp up scope.names scope.target scope.locals ⟨index, upper, captures⟩⟩
    have relates := directedMember (left := l) (right := r) lo hi
    simpa only [stripped, stripTyp, l, r, MemberType.asType] using relates
  | .TFn input (.mk body) => by
    rw [strippedFn]
    apply directedFunction (left := ⟨.empty, ⟨index, input, raw⟩, .mk body⟩)
    · exact stripApprox input captures raw same exact (!up)
    · intro fresh
      exact stripApprox (body .only) captures _ (same.under (index + 1) fresh _) exact up
  | .TOnlySelection owner => by
    cases owner with
    | val v =>
      cases v
      case onlyTypeDef body =>
        let member : MemberType := ⟨.empty, ⟨index, body, raw⟩, body⟩
        have has : Has ctx ⟨.empty, index, .val (.onlyTypeDef body), raw⟩ member.asType := .has_mem body
        have approximation := stripApprox body captures raw same exact up
        simpa only [stripped, stripTyp, selection] using directedVia ⟨.sub_sel1 has, .sub_sel2 has⟩ approximation
      all_goals simpa only [stripped, stripTyp] using opaqueApprox ctx up scope.target (aliasCaptures scope.aliases) _
    | ref carrier under =>
      unfold stripped
      rw [stripTyp]
      cases localSlot : scope.locals under.sourceIndex.down with
      | some slot =>
        obtain ⟨fits, alias, found, named, present⟩ := same.localSlots _ _ localSlot
        refine rawRefApprox (carrier := carrier) up fits (rawAlias := some alias) found ?_ ?_
        · simp only [named, Option.getD_some]
        · simpa only [named, Option.getD_some] using present
      | none =>
        have preserved := same.remaining _ localSlot
        change raw.get under.sourceIndex.down = captures.get under.sourceIndex.down at preserved
        cases found : captures.get under.sourceIndex.down with
        | none =>
          cases named : scope.names under.sourceIndex.down with
          | none =>
            exact opaqueApprox ctx up scope.target (aliasCaptures scope.aliases) _
          | some slot =>
            obtain ⟨identity, fits, noAlias, present⟩ := same.ambient _ _ named
            refine rawRefApprox (carrier := carrier) up fits (rawAlias := none) (preserved.trans found) ?_ ?_
            · simpa only [noAlias, Option.getD_none] using identity
            · simpa only [noAlias, Option.getD_none] using present
        | some entry =>
          obtain ⟨sourceScope, body, captured, rfl, capturedExact⟩ := exactLookup exact found
          let member : MemberType := ⟨.empty, ⟨sourceScope, body, captured⟩, body⟩
          have has : Has ctx ⟨.empty, index, .ref carrier under, raw⟩ member.asType :=
            .has_cap rfl capturedExact (preserved.trans found)
          have approximation := stripApprox body captured captured (same.capture captured) capturedExact up
          exact directedVia ⟨.sub_sel1 has, .sub_sel2 has⟩ approximation
termination_by (sizeOf captures, stripDepth value (λ _ => .only))
decreasing_by
  all_goals subst_vars
  all_goals simp_wf
  all_goals first
  | apply Prod.Lex.right
    simp only [stripDepth]
    omega
  | apply Prod.Lex.left
    exact (lookupLimits found).2.2

/-- Collect all keys stored in a finite `NatBindings` map. -/
private def bindingKeys {T : Type 2} (entries : NatBindings T) : List Nat :=
  match entries with
  | .empty => []
  | .set previous key _ => key :: bindingKeys previous

/-- Any key absent from `bindingKeys` maps to `none`. -/
private theorem bindingKeysNone {T : Type 2} {entries : NatBindings T} {index}
    (absent : index ∉ bindingKeys entries) : entries index = none := by
  induction entries with
  | empty => rfl
  | set previous key _ ih =>
    simp only [bindingKeys, List.mem_cons, not_or] at absent
    change (if key = index then _ else previous index) = none
    rw [ite_eq_right (Ne.symm absent.1)]
    exact ih absent.2

/-- Weakening a hypothetical context preserves `Sub`, `SameBinding`, and `Has`. -/
private theorem subWeaken {ctx₁ ctx₂ left right} (sub : Sub ctx₁ left right)
    (extend : ∀ (index : Nat) (entry : SemTyp) (_found : ctx₁ index = some entry), ctx₂ index = some entry) :
    Sub ctx₂ left right := by
  have step {c₁ c₂ : NatBindings SemTyp}
      (ext : ∀ (index : Nat) (entry : SemTyp) (_found : c₁ index = some entry), c₂ index = some entry)
      (fresh : Nat) (input : SemTyp) (absent : fresh ∉ bindingKeys c₂) :
      ∀ (index : Nat) (entry : SemTyp) (_found : (c₁.set fresh input) index = some entry),
        (c₂.set fresh input) index = some entry := by
    intro index entry found
    by_cases same : fresh = index
    · simpa only [NatBindings.get, same, ↓reduceIte] using found
    · rw [NatBindings.get, ite_eq_right same] at found ⊢
      exact ext index entry found
  refine Sub.rec
    (motive_1 := λ c l r _ => ∀ {c₂} (_ext : ∀ (i : Nat) (e : SemTyp) (_f : c i = some e), c₂ i = some e), Sub c₂ l r)
    (motive_2 := λ c li ri l r _ => ∀ {c₂} (_ext : ∀ (i : Nat) (e : SemTyp) (_f : c i = some e), c₂ i = some e),
      SameBinding c₂ li ri l r)
    (motive_3 := λ c p t _ => ∀ {c₂} (_ext : ∀ (i : Nat) (e : SemTyp) (_f : c i = some e), c₂ i = some e), Has c₂ p t)
    (motive_4 := λ _ _ _ _ _ _ _ _ => True)
    (motive_5 := λ _ _ _ _ _ _ => True)
    (t := sub) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ extend
  · intro _ _ _ _ r _ _; exact .sub_bot r
  · intro _ _ _ _ l _ _; exact .sub_top l
  · intro _ _ _ _ _ _ _ _ _; exact .sub_lit
  · intro _ _ _ _ _ ih _ ext; exact .sub_and11 (ih ext)
  · intro _ _ _ _ _ ih _ ext; exact .sub_and12 (ih ext)
  · intro _ _ _ _ _ _ ih₁ ih₂ _ ext; exact .sub_and2 (ih₁ ext) (ih₂ ext)
  · intro _ _ _ _ _ ih _ ext; exact .sub_or21 (ih ext)
  · intro _ _ _ _ _ ih _ ext; exact .sub_or22 (ih ext)
  · intro _ _ _ _ _ _ ih₁ ih₂ _ ext; exact .sub_or1 (ih₁ ext) (ih₂ ext)
  · intro _ _ _ _ _ _ _ _; exact .sub_and_open
  · intro _ _ _ _ _ _ _ _; exact .sub_and_close
  · intro _ _ _ _ _ _ _ _; exact .sub_or_open
  · intro _ _ _ _ _ _ _ _; exact .sub_or_close
  · intro _ l a b _ _; exact .sub_or_elim l a b
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ls rs lo ro _ ih _ ext
    exact .sub_refl_sel ls rs lo ro (ih ext)
  · intro _ _ _ _ _ _ _ _ _ lnm rnm _ _; exact .sub_refl_sel_val lnm rnm
  · intro _ _ _ _ ih _ ext; exact .sub_sel1 (ih ext)
  · intro _ _ _ _ ih _ ext; exact .sub_sel2 (ih ext)
  · intro _ _ _ _ _ ihL ihU _ ext; exact .sub_mem (ihL ext) (ihU ext)
  · intro _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ ihL ihU _ ext
    exact .sub_mem_meet (ih₁ ext) (ih₂ ext) (ihL ext) (ihU ext)
  · intro _ _ _ excluded _ _ ihIn ihOut c₂ ext
    exact .sub_all (excluded ++ bindingKeys c₂) (ihIn ext) (λ fresh avail lf rf => by
      simp only [List.mem_append, not_or] at avail
      exact ihOut fresh avail.1 lf rf (step ext fresh _ avail.2))
  · intro _ _ _ _ excluded _ _ _ ih₁ ih₂ ihOut c₂ ext
    exact .sub_fn_meet (excluded ++ bindingKeys c₂) (ih₁ ext) (ih₂ ext) (λ fresh avail lf rf tf => by
      simp only [List.mem_append, not_or] at avail
      exact ihOut fresh avail.1 lf rf tf (step ext fresh _ avail.2))
  · intro _ _ _ _ _ _ ih₁ ih₂ _ ext; exact .sub_trans (ih₁ ext) (ih₂ ext)
  · intro _ _ _ _ _ lu ru b _ ext; exact .hypothetical lu ru (ext _ _ b)
  · intro _ _ _ _ _ _ lf rf _ _; exact .runtime lf rf
  · intro _ index _ _ lu ru _ c₂ _
    cases hC2 : c₂ index with
    | none => exact .unbound lu ru hC2
    | some _ => exact .hypothetical lu ru hC2
  · intro _ _ _ _ t _ _; exact .has_mem t
  · intro _ _ _ _ _ _ _ _ _ s u nr f _ ext; exact .has_var s u nr (ext _ _ f)
  · intro _ _ _ _ _ _ _ _ _ _ _ s ex f _ _; exact .has_cap s ex f
  · intro _ _ _ _ _ _ _ _ _ _ s u f ht cl _ _ _; exact .has_runtime s u f ht cl
  · intro _ _ _ _ _ _ ihH ihS _ ext; exact .has_sub (ihH ext) (ihS ext)
  all_goals intros; exact trivial

/-- Dual distributivity `(a ∨ c) ∧ (b ∨ c) <: (a ∧ b) ∨ c`. -/
private theorem subDistributeJoin {ctx a b c}
    (aRefl : Sub ctx a a) (bRefl : Sub ctx b b) (cRefl : Sub ctx c c) :
    Sub ctx (.meet (.join a c) (.join b c)) (.join (.meet a b) c) := by
  have h1 : Sub ctx (.meet (.join a c) (.join b c)) (.join (.meet (.join a c) b) (.meet (.join a c) c)) :=
    .sub_or_elim (.join a c) b c
  have h2 : Sub ctx (.meet (.join a c) b) (.meet b (.join a c)) :=
    .sub_and2 (.sub_and12 bRefl) (.sub_and11 (.sub_or1 (.sub_or21 aRefl) (.sub_or22 cRefl)))
  have h3 : Sub ctx (.meet b (.join a c)) (.join (.meet b a) (.meet b c)) := .sub_or_elim b a c
  have h4 : Sub ctx (.join (.meet b a) (.meet b c)) (.join (.meet a b) c) :=
    .sub_or1 (.sub_or21 (.sub_and2 (.sub_and12 aRefl) (.sub_and11 bRefl))) (.sub_or22 (.sub_and12 cRefl))
  exact .sub_trans h1 (.sub_or1 (.sub_trans h2 (.sub_trans h3 h4)) (.sub_or22 (.sub_and12 cRefl)))

/-- Ambient `StripScope` with no open local binders or aliases. -/
private def ambientScope (names : SlotMap) (target : Nat) : StripScope :=
  ⟨target, names, λ _ => none, .empty⟩

/-- Context correspondence linking compiler bindings to semantic bindings under a renaming `names`. -/
private structure ctxOk (context : NatBindings CompilerTyp) (targetCtx : NatBindings SemTyp)
    (names : SlotMap) (target : Nat) : Prop where
  exact : ∀ (index : Nat) (entry : CompilerTyp) (_found : context index = some entry), exactCaptures entry
  named : ∀ (index : Nat) (entry : CompilerTyp) (_found : context index = some entry),
    ∃ (slot : Nat) (sem : SemTyp), names index = some slot ∧ slot ≤ target ∧
      targetCtx slot = some sem ∧ Sub targetCtx sem (stripped (ambientScope names target) true entry)
  onlyBound : ∀ (index slot : Nat) (_named : names index = some slot), ∃ entry, context index = some entry

section
variable {context targetCtx names target}

/-- Every ambient scope agrees with itself on all keys. -/
private theorem ambientAgreementSelf
    (ok : ctxOk context targetCtx names target) (self : CompilerTyp) :
    stripAgreement targetCtx (ambientScope names target) (ambientScope names target)
      self.n self.captured (λ _ => True) := by
  have allOk := uncapturedOkTrue self
  unfold uncapturedOk at allOk
  refine ⟨λ _ => .absent, λ key _ => ?_, λ key inScope _ => allOk.1 key inScope, allOk.2⟩
  dsimp only [ambientScope]
  cases hN : names key with
  | none => exact .absent
  | some slot =>
    obtain ⟨entry, hC⟩ := ok.onlyBound key slot hN
    obtain ⟨slot', sem, hN', hFits, hSem, _⟩ := ok.named key entry hC
    cases Option.some.inj (hN.symm.trans hN')
    exact .present hFits hFits rfl ⟨sem, by simpa [ambientScope, NatBindings.get] using hSem⟩

/-- Reflexivity of `stripped` under any valid ambient context. -/
private theorem strippedRefl (ok : ctxOk context targetCtx names target)
    (up : Bool) (self : CompilerTyp) :
    Sub targetCtx (stripped (ambientScope names target) up self) (stripped (ambientScope names target) up self) := by
  rcases self with ⟨idx, val, cap⟩
  have h := stripSub val cap (ambientAgreementSelf ok ⟨idx, val, cap⟩) up false
  cases up <;> exact h

/-- Contravariant stripping is always below covariant stripping. -/
private theorem strippedWiden (ok : ctxOk context targetCtx names target)
    (self : CompilerTyp) :
    Sub targetCtx (stripped (ambientScope names target) false self) (stripped (ambientScope names target) true self) := by
  rcases self with ⟨idx, val, cap⟩
  exact stripSub val cap (ambientAgreementSelf ok ⟨idx, val, cap⟩) true true

/-- Extending `names` at a fresh key preserves agreement on every key strictly below `fresh`. -/
private theorem ambientAgreementExtend
    (ok : ctxOk context targetCtx names target) {fresh fresh'} (self : CompilerTyp)
    (below : uncapturedOk (λ index => index < fresh) self) (input : SemTyp) :
    stripAgreement (targetCtx.set fresh' input) (ambientScope names target)
      (ambientScope (withSlot names fresh fresh') (max target fresh'))
      self.n self.captured (λ index => index < fresh) := by
  unfold uncapturedOk at below
  refine ⟨λ _ => .absent, λ key keyFit => ?_, λ key inScope _ => below.1 key inScope, below.2⟩
  have ne : key ≠ fresh := by omega
  dsimp only [ambientScope]
  simp only [withSlot, ite_eq_right ne]
  cases hN : names key with
  | none => exact .absent
  | some slot =>
    obtain ⟨entry, hC⟩ := ok.onlyBound key slot hN
    obtain ⟨slot', sem, hN', hFits, hSem, _⟩ := ok.named key entry hC
    cases Option.some.inj (hN.symm.trans hN')
    exact .present hFits (Nat.le_trans hFits (Nat.le_max_left _ _)) rfl
      (keyStillPresent ⟨sem, hSem⟩ fresh' input)

/-- Extending a valid context with a fresh compiler binding preserves `ctxOk`. -/
private theorem ctxOkExtend (ok : ctxOk context targetCtx names target)
    {fresh fresh' inputTyp} (freshAboveCtx : CompilerTyp.bindingIndex context < fresh)
    (freshAboveInput : uncapturedOk (λ index => index < fresh) inputTyp)
    (inputExact : exactCaptures inputTyp) (freshAbsent : targetCtx fresh' = none) :
    ctxOk (context.set fresh inputTyp)
      (targetCtx.set fresh' (stripped (ambientScope names target) true inputTyp))
      (withSlot names fresh fresh') (max target fresh') := by
  let targetCtx' := targetCtx.set fresh' (stripped (ambientScope names target) true inputTyp)
  have hWeaken : ∀ (i : Nat) (e : SemTyp) (_f : targetCtx i = some e), targetCtx' i = some e := by
    intro i e f
    have ne : fresh' ≠ i := λ h => by rw [h, f] at freshAbsent; cases freshAbsent
    simpa only [targetCtx', NatBindings.get, ite_eq_right ne] using f
  refine ⟨?_, ?_, ?_⟩
  · intro index entry found
    by_cases same : fresh = index
    · subst index
      cases Option.some.inj (by simpa only [NatBindings.get, ↓reduceIte] using found)
      exact inputExact
    · exact ok.exact index entry (by simpa only [NatBindings.get, ite_eq_right same] using found)
  · intro index entry found
    by_cases same : fresh = index
    · subst index
      cases Option.some.inj (by simpa only [NatBindings.get, ↓reduceIte] using found)
      refine ⟨fresh', stripped (ambientScope names target) true inputTyp,
        by simp [withSlot], Nat.le_max_right _ _, by simp [NatBindings.get], ?_⟩
      rcases inputTyp with ⟨iN, iVal, iCap⟩
      exact stripSub iVal iCap (ambientAgreementExtend ok ⟨iN, iVal, iCap⟩ freshAboveInput _) true false
    · have hOld : context index = some entry := by simpa only [NatBindings.get, ite_eq_right same] using found
      obtain ⟨slot, sem, hN, hFits, hSem, hSub⟩ := ok.named index entry hOld
      have hEntryFit : CompilerTyp.scopeIndex entry < fresh :=
        Nat.lt_of_le_of_lt (lookupLimits hOld).2.1 freshAboveCtx
      refine ⟨slot, sem, by simpa only [withSlot, ite_eq_right (Ne.symm same)] using hN,
        Nat.le_trans hFits (Nat.le_max_left _ _), hWeaken slot sem hSem, ?_⟩
      rcases entry with ⟨eN, eVal, eCap⟩
      have hShift : Sub targetCtx' (stripped (ambientScope names target) true ⟨eN, eVal, eCap⟩)
          (stripped (ambientScope (withSlot names fresh fresh') (max target fresh')) true ⟨eN, eVal, eCap⟩) :=
        stripSub eVal eCap (ambientAgreementExtend ok ⟨eN, eVal, eCap⟩ (uncapturedOkBelow hEntryFit) _) true false
      exact .sub_trans (subWeaken hSub hWeaken) hShift
  · intro index slot named
    by_cases same : index = fresh
    · subst index
      exact ⟨inputTyp, by simp [NatBindings.get]⟩
    · simp only [withSlot, ite_eq_right same] at named
      obtain ⟨entry, hOld⟩ := ok.onlyBound index slot named
      exact ⟨entry, by simpa only [NatBindings.get, ite_eq_right (Ne.symm same)] using hOld⟩

/-- Unfolding `stripped` on `CompilerTyp.mergeTypes` produces an explicit syntactic intersection or union. -/
private theorem strippedMergeTypes (names : SlotMap) (target : Nat) (up union : Bool)
    (left right : CompilerTyp) :
    let sc := ambientScope names target
    stripped sc up (CompilerTyp.mergeTypes union left right) =
      .closure .empty ⟨target,
        if union then
          .TOr (stripTyp up names target (λ _ => none) left) (stripTyp up names target (λ _ => none) right)
        else
          .TAnd (stripTyp up names target (λ _ => none) left) (stripTyp up names target (λ _ => none) right),
        .empty⟩ := by
  rcases left with ⟨lm, lval, lcap⟩
  rcases right with ⟨rm, rval, rcap⟩
  cases union <;>
  · dsimp only [ambientScope, stripped, aliasCaptures, CompilerTyp.mergeTypes, lattice]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [stripTyp]
    rw [stripTyp, stripTyp]
    simp only [NatBindings.get, Parameters.Under.sourceIndex, CompilerTyp.exactMember]
    rfl

/-- Paired stripped slots are equivalent in both subtyping directions at any fixed stripping polarity. -/
private theorem stripRefDir {ctx left right a b} (paired : pairedSlots ctx left right a b) (u dir : Bool) :
    directed dir ctx (.closure .empty ⟨left.target, stripRef u a left.target, aliasCaptures left.aliases⟩)
      (.closure .empty ⟨right.target, stripRef u b right.target, aliasCaptures right.aliases⟩) := by
  cases paired with
  | absent =>
    cases u <;> cases dir <;> first | exact .sub_top _ | exact .sub_bot _
  | @present l r leftFits rightFits same available =>
    obtain ⟨leftUnder, leftFound, leftSlot⟩ := referenceFound leftFits
    obtain ⟨rightUnder, rightFound, rightSlot⟩ := referenceFound rightFits
    have fromLeft := referenceAlias (source := SerialParams l) (carrier := .only)
      leftSlot (aliasCapturesGet left.aliases l) (by simpa only [Option.getD_map] using same) available
    have fromRight := referenceAlias (source := SerialParams r) (carrier := .only)
      rightSlot (aliasCapturesGet right.aliases r) (by simp [Option.getD_map]) available
    rw [stripRefFound leftFound, stripRefFound rightFound]
    cases dir
    · exact .sub_trans fromRight.1 fromLeft.2
    · exact .sub_trans fromLeft.1 fromRight.2

/-- Relating an opened stripped function body to the stripped instantiation at a fresh alias. -/
private theorem stripInstantiate {fresh fresh' inputTyp fnN}
    (ok : ctxOk context targetCtx names target)
    (body : Typ (fnN + 1)) (fnCap : NatBindings CompilerTyp)
    (fnBelow : uncapturedOk (λ index => index < fresh) ⟨fnN, .TTop, fnCap⟩)
    (up : Bool) :
    let sc := ambientScope names target
    let sc' := ambientScope (withSlot names fresh fresh') (max target fresh')
    let targetCtx' := targetCtx.set fresh' (stripped sc true inputTyp)
    let opened : SemTyp := stripped ⟨target + 1, names, withSlot (λ _ => none) (fnN + 1) (target + 1),
      (.empty : NatBindings _).set (target + 1) ⟨fresh'⟩⟩ up ⟨fnN + 1, body, fnCap⟩
    let inst : SemTyp := stripped sc' up (CompilerTyp.instantiate ⟨fnN + 1, body, fnCap⟩ (CompilerTyp.memberAlias fresh))
    Sub targetCtx' opened inst ∧ Sub targetCtx' inst opened := by
  let sc := ambientScope names target
  let sc' := ambientScope (withSlot names fresh fresh') (max target fresh')
  let targetCtx' := targetCtx.set fresh' (stripped sc true inputTyp)
  have hAux : ∀ {idx} (val : Typ idx) (lSc rSc : StripScope) (c : NatBindings SemTyp)
      (hLocal : ∀ (i : Nat),
        (i = fnN + 1 ∧ lSc.locals i = some (target + 1) ∧ rSc.locals i = none ∧
          lSc.aliases (target + 1) = some ⟨fresh'⟩ ∧ target + 1 ≤ lSc.target ∧
          (∃ e, c fresh' = some e)) ∨
        pairedSlots c lSc rSc (lSc.locals i) (rSc.locals i))
      (hFree : ∀ (i : Nat) (_fit : i < fresh), pairedSlots c lSc rSc (lSc.names i) (rSc.names i))
      (hFreshR : ∃ (rSlot : Nat), rSc.names fresh = some rSlot ∧ rSlot ≤ rSc.target ∧
        ((rSc.aliases rSlot).getD ⟨rSlot⟩).down = fresh' ∧ (∃ e, c fresh' = some e))
      (hReach : ∀ (i : Nat) (_le : i ≤ idx) (_free : lSc.locals i = none), i ≤ fnN)
      (u dir : Bool),
      directed dir c (stripped lSc u ⟨idx, val, fnCap⟩)
        (stripped rSc u ⟨idx, val, fnCap.set (fnN + 1) (CompilerTyp.memberAlias fresh)⟩) := by
    intro idx val
    induction hDepth : stripDepth val (λ _ => .only) using Nat.strongRecOn generalizing idx with
    | ind depth ih =>
      intro lSc rSc c hLocal hFree hFreshR hReach u dir
      match val with
      | .TTop => simp only [stripped, stripTyp]; cases dir <;> exact .sub_top _
      | .TBot => simp only [stripped, stripTyp]; cases dir <;> exact .sub_bot _
      | .TLit => simp only [stripped, stripTyp]; cases dir <;> exact .sub_lit
      | .TAnd first second =>
        have h1 := ih (stripDepth first (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega)
          first rfl lSc rSc c hLocal hFree hFreshR hReach u dir
        have h2 := ih (stripDepth second (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega)
          second rfl lSc rSc c hLocal hFree hFreshR hReach u dir
        simpa only [stripped, stripTyp] using directedAnd h1 h2
      | .TOr first second =>
        have h1 := ih (stripDepth first (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega)
          first rfl lSc rSc c hLocal hFree hFreshR hReach u dir
        have h2 := ih (stripDepth second (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega)
          second rfl lSc rSc c hLocal hFree hFreshR hReach u dir
        simpa only [stripped, stripTyp] using directedOr h1 h2
      | .TOnlyMember lower upper =>
        have lo := ih (stripDepth lower (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega)
          lower rfl lSc rSc c hLocal hFree hFreshR hReach (!u) (!dir)
        have hi := ih (stripDepth upper (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega)
          upper rfl lSc rSc c hLocal hFree hFreshR hReach u dir
        let l : MemberType := ⟨.empty, ⟨lSc.target, stripTyp (!u) lSc.names lSc.target lSc.locals
          ⟨idx, lower, fnCap⟩, aliasCaptures lSc.aliases⟩,
          stripTyp u lSc.names lSc.target lSc.locals ⟨idx, upper, fnCap⟩⟩
        let r : MemberType := ⟨.empty, ⟨rSc.target, stripTyp (!u) rSc.names rSc.target rSc.locals
          ⟨idx, lower, fnCap.set (fnN + 1) (CompilerTyp.memberAlias fresh)⟩, aliasCaptures rSc.aliases⟩,
          stripTyp u rSc.names rSc.target rSc.locals ⟨idx, upper, fnCap.set (fnN + 1) (CompilerTyp.memberAlias fresh)⟩⟩
        simpa only [stripped, stripTyp, l, r, MemberType.asType] using
          directedMember (left := l) (right := r) lo hi
      | .TFn input (.mk outBody) =>
        have hDepthEq : depth = max (stripDepth input (λ _ => .only)) (stripDepth (outBody .only) (λ _ => .only)) + 1 :=
          hDepth.symm
        rw [strippedFn, strippedFn]
        apply directedFunction
        · exact ih (stripDepth input (λ _ => .only)) (by omega)
            input rfl lSc rSc c hLocal hFree hFreshR hReach (!u) (!dir)
        · intro k
          generalize (if dir then _ else _) = nextIn
          have hLocal' : ∀ (i : Nat),
              (i = fnN + 1 ∧ (lSc.under (idx + 1) k).locals i = some (target + 1) ∧
                (rSc.under (idx + 1) k).locals i = none ∧
                (lSc.under (idx + 1) k).aliases (target + 1) = some ⟨fresh'⟩ ∧
                target + 1 ≤ (lSc.under (idx + 1) k).target ∧
                (∃ e, (c.set k nextIn) fresh' = some e)) ∨
              pairedSlots (c.set k nextIn) (lSc.under (idx + 1) k) (rSc.under (idx + 1) k)
                ((lSc.under (idx + 1) k).locals i) ((rSc.under (idx + 1) k).locals i) := by
            intro i
            by_cases atBinder : i = idx + 1
            · right
              simpa only [StripScope.under, withSlot, atBinder, ↓reduceIte] using
                pairedSlotsFresh c lSc rSc (idx + 1) k nextIn
            · cases hLocal i with
              | inl special =>
                obtain ⟨eqFn, hL, hR, hAl, hFit, hPres⟩ := special
                left
                have neTop : lSc.target + 1 ≠ target + 1 := by omega
                exact ⟨eqFn, by simpa only [StripScope.under, withSlot, ite_eq_right atBinder] using hL,
                  by simpa only [StripScope.under, withSlot, ite_eq_right atBinder] using hR,
                  by simpa only [StripScope.under, NatBindings.get, ite_eq_right neTop] using hAl,
                  Nat.le_succ_of_le hFit, keyStillPresent hPres k nextIn⟩
              | inr paired =>
                right
                simpa only [StripScope.under, withSlot, ite_eq_right atBinder] using
                  pairedSlotsUnder paired (idx + 1) k nextIn
          have hFreshR' : ∃ (rSlot : Nat), (rSc.under (idx + 1) k).names fresh = some rSlot ∧
              rSlot ≤ (rSc.under (idx + 1) k).target ∧
              (((rSc.under (idx + 1) k).aliases rSlot).getD ⟨rSlot⟩).down = fresh' ∧
              (∃ e, (c.set k nextIn) fresh' = some e) := by
            obtain ⟨rSlot, hRN, hRFit, hRAl, hRPres⟩ := hFreshR
            have neTop : rSc.target + 1 ≠ rSlot := Nat.ne_of_gt (Nat.lt_succ_of_le hRFit)
            exact ⟨rSlot, hRN, Nat.le_succ_of_le hRFit,
              by simpa only [StripScope.under, NatBindings.get, ite_eq_right neTop] using hRAl,
              keyStillPresent hRPres k nextIn⟩
          have hReach' : ∀ (i : Nat) (_le : i ≤ idx + 1) (_free : (lSc.under (idx + 1) k).locals i = none),
              i ≤ fnN := by
            intro i hLe hFr
            by_cases atBinder : i = idx + 1
            · simp [StripScope.under, withSlot, atBinder] at hFr
            · simp only [StripScope.under, withSlot, ite_eq_right atBinder] at hFr
              exact hReach i (by omega) hFr
          exact ih (stripDepth (outBody .only) (λ _ => .only)) (by omega)
            (outBody .only) rfl (lSc.under (idx + 1) k) (rSc.under (idx + 1) k) (c.set k nextIn)
            hLocal' (λ i fit => pairedSlotsUnder (hFree i fit) (idx + 1) k nextIn) hFreshR' hReach' u dir
      | .TOnlySelection owner =>
        cases owner with
        | val value =>
          cases value with
          | onlyTypeDef inner =>
            simpa only [stripped, stripTyp] using
              ih (stripDepth inner (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega)
                inner rfl lSc rSc c hLocal hFree hFreshR hReach u dir
          | lit _ =>
            simpa only [stripped, stripTyp] using
              stripRefDir ((.absent : pairedSlots c lSc rSc none none)) u dir
          | fn _ _ =>
            simpa only [stripped, stripTyp] using
              stripRefDir ((.absent : pairedSlots c lSc rSc none none)) u dir
          | fnPrimitive _ _ =>
            simpa only [stripped, stripTyp] using
              stripRefDir ((.absent : pairedSlots c lSc rSc none none)) u dir
        | ref carrier under =>
          cases hLocal under.sourceIndex.down with
          | inl special =>
            obtain ⟨eqFn, hL, hR, hAl, hFit, hPres⟩ := special
            obtain ⟨rSlot, hRN, hRFit, hRAl, _⟩ := hFreshR
            have paired : pairedSlots c lSc rSc (some (target + 1)) (some rSlot) :=
              .present hFit hRFit (by simp [hAl, hRAl]) (by simpa only [hRAl] using hPres)
            have hLRef : stripped lSc u ⟨idx, .TOnlySelection (.ref carrier under), fnCap⟩ =
                .closure .empty ⟨lSc.target, stripRef u (some (target + 1)) lSc.target, aliasCaptures lSc.aliases⟩ := by
              simp only [stripped, stripTyp, hL]
            have hRRef : stripped rSc u
                ⟨idx, .TOnlySelection (.ref carrier under), fnCap.set (fnN + 1) (CompilerTyp.memberAlias fresh)⟩ =
                .closure .empty ⟨rSc.target, stripRef u (some rSlot) rSc.target, aliasCaptures rSc.aliases⟩ := by
              have hCapHit : (fnCap.set (fnN + 1) (CompilerTyp.memberAlias fresh)).get under.sourceIndex.down =
                  some (CompilerTyp.memberAlias fresh) := by
                simp [NatBindings.get, eqFn]
              dsimp only [stripped]
              rw [stripTyp]
              rw [hR, hCapHit]
              dsimp only [CompilerTyp.memberAlias, CompilerTyp.exactMember]
              rw [stripTyp]
              simp only [NatBindings.get, Parameters.Under.sourceIndex, hRN]
            rw [hLRef, hRRef]
            exact stripRefDir paired u dir
          | inr paired =>
            generalize hL : lSc.locals under.sourceIndex.down = lSlot at paired
            generalize hR : rSc.locals under.sourceIndex.down = rSlot at paired
            cases paired with
            | present leftFit rightFit identity present =>
              simpa only [stripped, stripTyp, hL, hR] using
                stripRefDir (.present leftFit rightFit identity present) u dir
            | absent =>
              have hLe : under.sourceIndex.down ≤ fnN := hReach _ (underIndexLe under rfl) hL
              have hNe : fnN + 1 ≠ under.sourceIndex.down := by omega
              have hFnOk := fnBelow
              unfold uncapturedOk at hFnOk
              have hKeyOk := hFnOk.1 _ hLe
              cases hFound : fnCap.get under.sourceIndex.down with
              | none =>
                rw [hFound] at hKeyOk
                have hSetFound : (fnCap.set (fnN + 1) (CompilerTyp.memberAlias fresh)).get under.sourceIndex.down = none := by
                  rw [NatBindings.get, ite_eq_right hNe, hFound]
                dsimp only [stripped]
                rw [stripTyp, stripTyp]
                rw [hL, hR, hFound, hSetFound]
                exact stripRefDir (hFree _ hKeyOk) u dir
              | some entry =>
                have hSetFound : (fnCap.set (fnN + 1) (CompilerTyp.memberAlias fresh)).get under.sourceIndex.down = some entry := by
                  rw [NatBindings.get, ite_eq_right hNe, hFound]
                rcases entry with ⟨scope, eVal, eCap⟩
                cases eVal
                case TOnlyMember lower upper =>
                  have eOk : uncapturedOk (λ index => index < fresh) ⟨scope, .TOnlyMember lower upper, eCap⟩ :=
                    hFnOk.2 _ _ hFound
                  have eOkUnfold := eOk
                  unfold uncapturedOk at eOkUnfold
                  have agree : stripAgreement c { lSc with locals := λ _ => none } { rSc with locals := λ _ => none }
                      scope eCap (λ index => index < fresh) :=
                    ⟨λ _ => .absent, λ k fit => by
                      have p := hFree k fit
                      generalize lSc.names k = a at p ⊢
                      generalize rSc.names k = b at p ⊢
                      cases p with
                      | absent => exact .absent
                      | present f1 f2 id pres => exact .present f1 f2 id pres,
                      λ k inS _ => eOkUnfold.1 k inS, eOkUnfold.2⟩
                  have agreeRev : stripAgreement c { rSc with locals := λ _ => none } { lSc with locals := λ _ => none }
                      scope eCap (λ index => index < fresh) :=
                    ⟨λ _ => .absent, λ k fit => by
                      have p := hFree k fit
                      generalize lSc.names k = a at p ⊢
                      generalize rSc.names k = b at p ⊢
                      cases p with
                      | absent => exact .absent
                      | present f1 f2 id pres => exact .present f2 f1 id.symm (by simpa only [← id] using pres),
                      λ k inS _ => eOkUnfold.1 k inS, eOkUnfold.2⟩
                  dsimp only [stripped]
                  rw [stripTyp, stripTyp]
                  rw [hL, hR, hFound, hSetFound]
                  cases u <;> cases dir
                  · exact stripSub upper eCap agree false false
                  · exact stripSub upper eCap agreeRev false false
                  · exact stripSub upper eCap agreeRev true false
                  · exact stripSub upper eCap agree true false
                all_goals
                  rw [hFound] at hKeyOk
                  dsimp only [stripped]
                  rw [stripTyp, stripTyp]
                  rw [hL, hR, hFound, hSetFound]
                  exact stripRefDir (hFree _ hKeyOk) u dir
  let lSc0 : StripScope := ⟨target + 1, names, withSlot (λ _ => none) (fnN + 1) (target + 1),
    (.empty : NatBindings _).set (target + 1) ⟨fresh'⟩⟩
  have hLocal0 : ∀ (i : Nat),
      (i = fnN + 1 ∧ lSc0.locals i = some (target + 1) ∧ sc'.locals i = none ∧
        lSc0.aliases (target + 1) = some ⟨fresh'⟩ ∧ target + 1 ≤ lSc0.target ∧
        (∃ e, targetCtx' fresh' = some e)) ∨
      pairedSlots targetCtx' lSc0 sc' (lSc0.locals i) (sc'.locals i) := by
    intro i
    by_cases same : i = fnN + 1
    · left
      exact ⟨same, by simp [lSc0, withSlot, same], rfl, by simp [lSc0, NatBindings.get], Nat.le_refl _,
        ⟨stripped sc true inputTyp, by simp [targetCtx', NatBindings.get]⟩⟩
    · right
      simp only [lSc0, sc', ambientScope, withSlot, ite_eq_right same]
      exact .absent
  have hFree0 : ∀ (i : Nat) (_fit : i < fresh), pairedSlots targetCtx' lSc0 sc' (lSc0.names i) (sc'.names i) := by
    intro i fit
    have ne : i ≠ fresh := by omega
    dsimp only [lSc0, sc', ambientScope]
    simp only [withSlot, ite_eq_right ne]
    cases hN : names i with
    | none => exact .absent
    | some slot =>
      obtain ⟨entry, hC⟩ := ok.onlyBound i slot hN
      obtain ⟨slot', sem, hN', hFits, hSem, _⟩ := ok.named i entry hC
      cases Option.some.inj (hN.symm.trans hN')
      have neTop : target + 1 ≠ slot := by omega
      exact .present (Nat.le_succ_of_le hFits) (Nat.le_trans hFits (Nat.le_max_left _ _))
        (by simp [NatBindings.get, ite_eq_right neTop])
        (keyStillPresent ⟨sem, hSem⟩ fresh' (stripped sc true inputTyp))
  have hFreshR0 : ∃ (rSlot : Nat), sc'.names fresh = some rSlot ∧ rSlot ≤ sc'.target ∧
      ((sc'.aliases rSlot).getD ⟨rSlot⟩).down = fresh' ∧ (∃ e, targetCtx' fresh' = some e) :=
    ⟨fresh', by simp [sc', ambientScope, withSlot], Nat.le_max_right _ _, by simp [sc', ambientScope, NatBindings.get],
      ⟨stripped sc true inputTyp, by simp [targetCtx', NatBindings.get]⟩⟩
  have hReach0 : ∀ (i : Nat) (_le : i ≤ fnN + 1) (_free : lSc0.locals i = none), i ≤ fnN := by
    intro i hLe hFr
    by_cases same : i = fnN + 1
    · simp [lSc0, withSlot, same] at hFr
    · omega
  exact ⟨hAux body lSc0 sc' targetCtx' hLocal0 hFree0 hFreshR0 hReach0 up true,
    hAux body lSc0 sc' targetCtx' hLocal0 hFree0 hFreshR0 hReach0 up false⟩

/-- Package an applied function body parameterized by a fresh compiler slot into a stripped `FunctionType`. -/
private def bodyFn (names : SlotMap) (target fresh : Nat) (inputTyp body : CompilerTyp) : FunctionType :=
  ⟨.empty, ⟨target, stripTyp true names target (λ _ => none) inputTyp, .empty⟩,
    .mk (λ _ => stripTyp true (withSlot names fresh (target + 1)) (target + 1) (λ _ => none) body)⟩

/-- Opening `bodyFn` at `fresh'` is equivalent to stripping `body` under `withSlot names fresh fresh'`. -/
private theorem bodyFnOpenEq {fresh fresh'}
    (ok : ctxOk context targetCtx names target) (inputTyp body : CompilerTyp) :
    let sc := ambientScope names target
    let sc' := ambientScope (withSlot names fresh fresh') (max target fresh')
    let targetCtx' := targetCtx.set fresh' (stripped sc true inputTyp)
    Sub targetCtx' ((bodyFn names target fresh inputTyp body).openOutput fresh') (stripped sc' true body) ∧
      Sub targetCtx' (stripped sc' true body) ((bodyFn names target fresh inputTyp body).openOutput fresh') := by
  let sc := ambientScope names target
  let sc' := ambientScope (withSlot names fresh fresh') (max target fresh')
  let targetCtx' := targetCtx.set fresh' (stripped sc true inputTyp)
  let lSc : StripScope := ⟨target + 1, withSlot names fresh (target + 1), λ _ => none,
    (.empty : NatBindings _).set (target + 1) ⟨fresh'⟩⟩
  have hAll := uncapturedOkTrue body
  unfold uncapturedOk at hAll
  have hPaired : ∀ (key : Nat), pairedSlots targetCtx' lSc sc' (lSc.names key) (sc'.names key) := by
    intro key
    by_cases same : key = fresh
    · subst key
      dsimp only [lSc, sc', ambientScope]
      simp only [withSlot, ↓reduceIte]
      exact .present (Nat.le_refl _) (Nat.le_max_right _ _)
        (by simp [NatBindings.get])
        ⟨stripped sc true inputTyp, by simp [targetCtx', NatBindings.get]⟩
    · dsimp only [lSc, sc', ambientScope]
      simp only [withSlot, ite_eq_right same]
      cases hN : names key with
      | none => exact .absent
      | some slot =>
        obtain ⟨entry, hC⟩ := ok.onlyBound key slot hN
        obtain ⟨slot', sem, hN', hFits, hSem, _⟩ := ok.named key entry hC
        cases Option.some.inj (hN.symm.trans hN')
        have neTop : target + 1 ≠ slot := by omega
        exact .present (Nat.le_succ_of_le hFits) (Nat.le_trans hFits (Nat.le_max_left _ _))
          (by simp [NatBindings.get, ite_eq_right neTop])
          (keyStillPresent ⟨sem, hSem⟩ fresh' (stripped sc true inputTyp))
  have agree : stripAgreement targetCtx' lSc sc' body.n body.captured (λ _ => True) :=
    ⟨λ _ => .absent, λ key _ => hPaired key, λ key inS _ => hAll.1 key inS, hAll.2⟩
  have agreeRev : stripAgreement targetCtx' sc' lSc body.n body.captured (λ _ => True) :=
    ⟨λ _ => .absent, λ key _ => by
      have p := hPaired key
      generalize lSc.names key = a at p ⊢
      generalize sc'.names key = b at p ⊢
      cases p with
      | absent => exact .absent
      | present f1 f2 id pres => exact .present f2 f1 id.symm (by simpa only [← id] using pres),
      λ key inS _ => hAll.1 key inS, hAll.2⟩
  rcases body with ⟨bN, bVal, bCap⟩
  exact ⟨stripSub bVal bCap agree true false, stripSub bVal bCap agreeRev true false⟩

/-- Every entry remaining after `CompilerTyp.without` came from the original bindings map. -/
private theorem withoutLookup {entries target index entry}
    (found : CompilerTyp.without entries target index = some entry) :
    index ≠ target ∧ entries index = some entry := by
  induction entries with
  | empty => cases found
  | set previous key value ih =>
    unfold CompilerTyp.without at found
    dsimp only at found
    by_cases hSkip : (key == target) = true
    · simp only [hSkip, ↓reduceIte] at found
      obtain ⟨hNe, hPrev⟩ := ih found
      have hEq : key = target := eq_of_beq hSkip
      exact ⟨hNe, by rw [NatBindings.get, ite_eq_right (by omega)]; exact hPrev⟩
    · simp only [hSkip, Bool.false_eq_true, ↓reduceIte] at found
      by_cases same : key = index
      · subst index
        cases Option.some.inj (by simpa only [NatBindings.get, ↓reduceIte] using found)
        exact ⟨λ eq => hSkip (by rw [eq, beq_self_eq_true]), by simp [NatBindings.get]⟩
      · rw [NatBindings.get, ite_eq_right same] at found
        obtain ⟨hNe, hPrev⟩ := ih found
        exact ⟨hNe, by rw [NatBindings.get, ite_eq_right same]; exact hPrev⟩

/-- Every key stored in `bounds` also exists in `context`. -/
private def allKeysInCtx (context bounds : NatBindings CompilerTyp) : Prop :=
  ∀ (index : Nat) (entry : CompilerTyp) (_found : bounds index = some entry), ∃ ctxEntry, context index = some ctxEntry

/-- Empty bounds trivially satisfy `allKeysInCtx`. -/
private theorem allKeysInCtxEmpty (context : NatBindings CompilerTyp) : allKeysInCtx context .empty :=
  λ _ _ found => by cases found

/-- Any context satisfies `allKeysInCtx` with itself. -/
private theorem allKeysInCtxSelf (context : NatBindings CompilerTyp) : allKeysInCtx context context :=
  λ _ entry found => ⟨entry, found⟩

/-- Adding the same key to both `context` and `bounds` preserves `allKeysInCtx`. -/
private theorem allKeysInCtxSet {bounds} (ok : allKeysInCtx context bounds)
    (fresh : Nat) (entry : CompilerTyp) : allKeysInCtx (context.set fresh entry) (bounds.set fresh entry) := by
  intro index val found
  by_cases same : fresh = index
  · subst index
    exact ⟨entry, by simp [NatBindings.get]⟩
  · rw [NatBindings.get, ite_eq_right same] at found
    obtain ⟨ctxEntry, hOld⟩ := ok index val found
    exact ⟨ctxEntry, by simpa only [NatBindings.get, ite_eq_right same] using hOld⟩

/-- Merging a known left intersection result either keeps it or merges it with a right result. -/
private theorem mergeResultsSome {T : Type 2} {merge} {a : T} {res right}
    (found : mergeResults false merge (.yield (some a)) right = .yield (some res)) :
    res = a ∨ ∃ b, res = merge a b := by
  unfold mergeResults at found
  cases hR : right () with
  | outOfFuel => rw [hR] at found; cases found
  | yield opt =>
    rw [hR] at found
    cases opt with
    | none => exact .inl (Option.some.inj (Rec.Outcome.yield.inj found)).symm
    | some b => exact .inr ⟨b, (Option.some.inj (Rec.Outcome.yield.inj found)).symm⟩

/-- Projecting a declared member type only tightens its endpoints. -/
private theorem memberBoundsTightens {bounds lower upper cap l₁ u₁}
    (ok : ctxOk context targetCtx names target)
    (found : CompilerTyp.memberBounds ⟨m, .TOnlyMember lower upper, cap⟩ context bounds fuel = .yield (some (l₁, u₁))) :
    let sc := ambientScope names target
    Sub targetCtx (stripped sc true ⟨m, lower, cap⟩) (stripped sc true l₁) ∧
      Sub targetCtx (stripped sc false u₁) (stripped sc false ⟨m, upper, cap⟩) := by
  cases fuel with
  | zero =>
    unfold CompilerTyp.memberBounds CompilerTyp.project at found
    cases found
  | succ k =>
    unfold CompilerTyp.memberBounds CompilerTyp.project at found
    dsimp only [CompilerTyp.declaredMember, Rec.Outcome.flatMap] at found
    split at found
    · case h_1 mayInherit _ =>
      cases hMay : mayInherit.down
      · simp only [hMay, Bool.not_false, ↓reduceIte] at found
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (Rec.Outcome.yield.inj found))
        exact ⟨strippedRefl ok true ⟨m, lower, cap⟩, strippedRefl ok false ⟨m, upper, cap⟩⟩
      · simp only [hMay, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at found
        rcases mergeResultsSome found with hEq | ⟨⟨l', u'⟩, hEq⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
          exact ⟨strippedRefl ok true ⟨m, lower, cap⟩, strippedRefl ok false ⟨m, upper, cap⟩⟩
        · split at hEq
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
            exact ⟨strippedRefl ok true ⟨m, lower, cap⟩, strippedRefl ok false ⟨m, upper, cap⟩⟩
          · split at hEq
            · rename_i hBot2
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
              rcases l₁ with ⟨lN, lVal, lCap⟩
              rcases u₁ with ⟨uN, uVal, uCap⟩
              unfold CompilerTyp.isBottomInterval at hBot2
              cases lVal <;> try cases hBot2
              cases uVal <;> try cases hBot2
              exact ⟨by simp only [ambientScope, stripped, stripTyp]; exact .sub_top _,
                by simp only [ambientScope, stripped, stripTyp]; exact .sub_bot _⟩
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
              refine ⟨?_, ?_⟩
              · rw [strippedMergeTypes]
                exact .sub_trans (.sub_or21 (strippedRefl ok true ⟨m, lower, cap⟩)) .sub_or_close
              · rw [strippedMergeTypes]
                exact .sub_trans .sub_and_open (.sub_and11 (strippedRefl ok false ⟨m, upper, cap⟩))
    · cases found

/-- Lifting a context maps every stored compiler type to its empty-runtime closure. -/
private theorem liftContextGet {index} :
    liftContext context index = (context index).map (.closure .empty) := by
  induction context with
  | empty => rfl
  | set previous key entry ih =>
    simp only [liftContext, NatBindings.get]
    split
    · rfl
    · exact ih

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

/-- One fuel-attempt step of the iterative deepening loop inside `CompilerTyp.subtype`. -/
private def subtypeStep (left right : CompilerTyp) (context : NatBindings CompilerTyp) (attempt : Nat)
    (_state : Option (Rec.Outcome Bool) × Unit) : Id (ForInStep (Option (Rec.Outcome Bool) × Unit)) :=
  match CompilerTyp.subtypeWith left right context context context attempt with
  | .yield accepted => pure (.done (some (.yield accepted.down), ()))
  | _ =>
    match context with
    | .set _ _ _ =>
      match CompilerTyp.subtypeWith left right context .empty .empty attempt with
      | .yield ⟨false⟩ =>
        let equivalent := CompilerTyp.viaBounds context context ⟨true⟩ (CompilerTyp.combine ⟨false⟩)
          (λ lower bound _ =>
            let compare (l r : CompilerTyp) := CompilerTyp.subtypeWith l r context .empty .empty attempt
            CompilerTyp.combine ⟨false⟩ (compare lower bound) (λ _ => compare bound lower))
          attempt true
        match equivalent with
        | .yield ⟨true⟩ => pure (.done (some (.yield false), ()))
        | _ => pure (.yield (none, ()))
      | _ => pure (.yield (none, ()))
    | _ => pure (.yield (none, ()))

/-- Classify the outcome of a single `subtypeStep` attempt. -/
private theorem subtypeStepClassify (left right : CompilerTyp) (context : NatBindings CompilerTyp)
    (attempt : Nat) (state : Option (Rec.Outcome Bool) × Unit) :
    (∃ accepted, CompilerTyp.subtypeWith left right context context context attempt = .yield accepted ∧
      subtypeStep left right context attempt state = pure (.done (some (.yield accepted.down), ()))) ∨
    subtypeStep left right context attempt state = pure (.done (some (.yield false), ())) ∨
    subtypeStep left right context attempt state = pure (.yield (none, ())) := by
  unfold subtypeStep
  cases CompilerTyp.subtypeWith left right context context context attempt with
  | yield accepted => exact .inl ⟨accepted, rfl, rfl⟩
  | outOfFuel =>
    cases context with
    | empty => exact .inr (.inr rfl)
    | set prev idx val =>
      cases CompilerTyp.subtypeWith left right (prev.set idx val) .empty .empty attempt with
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

/-- Every `subtypeStep` invocation either exits with a final outcome or continues with `none`. -/
private theorem subtypeStepValid {left right} (attempt : Nat) (state : Option (Rec.Outcome Bool) × Unit) :
    (∃ r, subtypeStep left right context attempt state = pure (.done (some r, ()))) ∨
      subtypeStep left right context attempt state = pure (.yield (none, ())) := by
  rcases subtypeStepClassify left right context attempt state with
    ⟨accepted, _, hDone⟩ | hFalse | hYield
  · exact .inl ⟨.yield accepted.down, hDone⟩
  · exact .inl ⟨.yield false, hFalse⟩
  · exact .inr hYield

/-- The iterative deepening loop inside `CompilerTyp.subtype` after the `.TBot` fast path. -/
private def subtypeLoop (left right : CompilerTyp) (context : NatBindings CompilerTyp) (budget : Nat) :
    Rec.Outcome Bool :=
  match (forIn (List.range' 1 budget 1) ((none : Option (Rec.Outcome Bool)), ())
    (subtypeStep left right context)).run.1 with
  | some r => r
  | none => .outOfFuel

/-- Rewrite `CompilerTyp.subtype` into the `.TBot` guard followed by `subtypeLoop`. -/
private theorem subtypeEqLoop {left right} (budget : Nat) :
    CompilerTyp.subtype left right context budget =
      match right.value with
      | .TBot =>
        if CompilerTyp.noBottom left budget &&
            CompilerTyp.noBottomBounds context (λ typ => CompilerTyp.noBottom typ budget) then
          .yield false
        else subtypeLoop left right context budget
      | _ => subtypeLoop left right context budget := by
  have hFun : ∀ (f : (attempt : Nat) → (state : Option (Rec.Outcome Bool) × Unit) →
      Id (ForInStep (Option (Rec.Outcome Bool) × Unit)))
      (_hEq : ∀ (attempt : Nat) (state : Option (Rec.Outcome Bool) × Unit),
        f attempt state = subtypeStep left right context attempt state),
      forIn (List.range' 1 budget 1) ((none : Option (Rec.Outcome Bool)), ()) f =
        forIn (List.range' 1 budget 1) ((none : Option (Rec.Outcome Bool)), ())
          (subtypeStep left right context) := by
    intro f hEq
    have h : f = subtypeStep left right context := funext (λ a => funext (λ s => hEq a s))
    rw [h]
  unfold CompilerTyp.subtype
  cases right.value <;> dsimp only
  all_goals try (split; · rfl)
  all_goals
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    simp only [Std.Legacy.Range.size, Nat.add_sub_cancel, Nat.div_one]
    rw [hFun _ (λ attempt _ => by
      dsimp only [subtypeStep]
      cases CompilerTyp.subtypeWith left right context context context attempt with
      | yield _ => rfl
      | outOfFuel =>
        cases context with
        | empty => rfl
        | set prev idx val =>
          cases CompilerTyp.subtypeWith left right (prev.set idx val) .empty .empty attempt with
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
                    let compare (l r : CompilerTyp) :=
                      CompilerTyp.subtypeWith l r (prev.set idx val) .empty .empty attempt
                    CompilerTyp.combine ⟨false⟩ (compare lower bound) (λ _ => compare bound lower))
                  attempt true with
                | outOfFuel => rfl
                | yield eqAcc =>
                  cases eqAcc with
                  | up eb => cases eb <;> rfl)]
    dsimp only [subtypeLoop, Bind.bind, Pure.pure, Id.run]
    cases (forIn (List.range' 1 budget 1) ((none : Option (Rec.Outcome Bool)), ())
      (subtypeStep left right context)).1 <;> rfl

/-- Extract a successful `subtypeWith` attempt whenever `subtypeLoop` yields `true`. -/
private theorem subtypeLoopAttempt {left right budget}
    (accepted : subtypeLoop left right context budget = .yield true) :
    ∃ attempt, CompilerTyp.subtypeWith left right context context context attempt = .yield ⟨true⟩ := by
  unfold subtypeLoop at accepted
  cases hFor : (forIn (List.range' 1 budget 1) ((none : Option (Rec.Outcome Bool)), ())
      (subtypeStep left right context)).run.1 with
  | none => rw [hFor] at accepted; cases accepted
  | some r =>
    rw [hFor] at accepted
    dsimp only at accepted
    subst r
    obtain ⟨attempt, _, hHit⟩ := (forInEarlyExit (subtypeStep left right context) subtypeStepValid _).2 hFor
    rcases subtypeStepClassify left right context attempt (none, ()) with
      ⟨ok, hSub, hDone⟩ | hFalse | hCont
    · rw [hDone] at hHit
      have hTrue : ok.down = true :=
        Rec.Outcome.yield.inj (Option.some.inj (Prod.mk.inj (ForInStep.done.inj hHit)).1)
      cases ok; cases hTrue
      exact ⟨attempt, hSub⟩
    · rw [hFalse] at hHit; cases hHit
    · rw [hCont] at hHit; cases hHit

/-- Extract a successful `subtypeWith` attempt from a top-level `CompilerTyp.subtype` acceptance. -/
private theorem subtypeAttempt {left right}
    (accepted : CompilerTyp.subtype left right context fuel = .yield true) :
    ∃ attempt, CompilerTyp.subtypeWith left right context context context attempt = .yield ⟨true⟩ := by
  have hLoop : subtypeLoop left right context fuel = .yield true := by
    rw [subtypeEqLoop] at accepted
    cases hVal : right.value <;> rw [hVal] at accepted
    all_goals try (dsimp only at accepted; split at accepted; · cases accepted)
    all_goals exact accepted
  exact subtypeLoopAttempt hLoop

/-- Exactness of captures is preserved by `mergeTypes`. -/
private theorem exactCapturesMergeTypes {union left right}
    (leftExact : exactCaptures left) (rightExact : exactCaptures right) :
    exactCaptures (CompilerTyp.mergeTypes union left right) :=
  .set (.set .empty leftExact) rightExact

/-- Instantiating a type with an exact member alias preserves `exactCaptures`. -/
private theorem exactCapturesInstantiate {self} (exact : exactCaptures self) (index : Nat) :
    exactCaptures (CompilerTyp.instantiate self (CompilerTyp.memberAlias index)) :=
  .set exact .empty

/-- Changing only the syntactic value keeps `exactCaptures` unchanged. -/
private theorem exactCapturesValue {self : CompilerTyp} {val}
    (ex : exactCaptures self) : exactCaptures { self with value := val } := ex

/-- A disjunction combined with short-circuit `true` succeeds only when one branch succeeds. -/
private theorem combineTrue {left : Rec.Outcome CompilerTyp.Subtyping} {right}
    (accepted : CompilerTyp.combine ⟨true⟩ left right = .yield ⟨true⟩) :
    left = .yield ⟨true⟩ ∨ right () = .yield ⟨true⟩ := by
  unfold CompilerTyp.combine at accepted
  cases hL : left with
  | yield v =>
    rw [hL] at accepted
    cases v with
    | up b =>
      cases b
      · simp only [BEq.beq] at accepted
        exact .inr accepted
      · exact .inl rfl
  | outOfFuel =>
    rw [hL] at accepted
    cases hR : right () with
    | outOfFuel => rw [hR] at accepted; cases accepted
    | yield v =>
      rw [hR] at accepted
      cases v with
      | up b =>
        cases b
        · cases accepted
        · exact .inr rfl

/-- A conjunction combined with short-circuit `false` succeeds only when both branches succeed. -/
private theorem combineFalse {left : Rec.Outcome CompilerTyp.Subtyping} {right}
    (accepted : CompilerTyp.combine ⟨false⟩ left right = .yield ⟨true⟩) :
    left = .yield ⟨true⟩ ∧ right () = .yield ⟨true⟩ := by
  unfold CompilerTyp.combine at accepted
  cases hL : left with
  | yield v =>
    rw [hL] at accepted
    cases v with
    | up b =>
      cases b
      · cases accepted
      · simp only [BEq.beq] at accepted
        exact ⟨rfl, accepted⟩
  | outOfFuel =>
    rw [hL] at accepted
    cases hR : right () with
    | outOfFuel => rw [hR] at accepted; cases accepted
    | yield v =>
      rw [hR] at accepted
      cases v with
      | up b =>
        cases b <;> cases accepted

/-- Unpack `withResult` when its result differs from the absent fallback. -/
private theorem withResultSome {T R : Type 2} {res : Rec.Outcome (Option T)} {absent : R} {target next}
    (found : withResult res absent next = .yield target)
    (diff : absent ≠ target) : ∃ value, res = .yield (some value) ∧ next value = .yield target := by
  unfold withResult at found
  cases hRes : res with
  | outOfFuel => rw [hRes] at found; cases found
  | yield opt =>
    rw [hRes] at found
    cases opt with
    | none => exact absurd (Rec.Outcome.yield.inj found) diff
    | some val => exact ⟨val, rfl, found⟩

/-- Decompose `mergeResults false` yielding `some res`. -/
private theorem mergeResultsFalse {T : Type 2} {merge} {res : T} {left right}
    (found : mergeResults false merge left right = .yield (some res)) :
    left = .yield (some res) ∨ right () = .yield (some res) ∨
      ∃ a b, left = .yield (some a) ∧ right () = .yield (some b) ∧ res = merge a b := by
  unfold mergeResults at found
  cases hL : left with
  | outOfFuel =>
    rw [hL] at found
    cases hR : right () with
    | outOfFuel => rw [hR] at found; cases found
    | yield optR => rw [hR] at found; cases optR <;> cases found
  | yield optL =>
    rw [hL] at found
    cases optL with
    | none => exact .inr (.inl found)
    | some a =>
      cases hR : right () with
      | outOfFuel => rw [hR] at found; cases found
      | yield optR =>
        rw [hR] at found
        cases optR with
        | none =>
          cases Option.some.inj (Rec.Outcome.yield.inj found)
          exact .inl rfl
        | some b =>
          exact .inr (.inr ⟨a, b, rfl, rfl, (Option.some.inj (Rec.Outcome.yield.inj found)).symm⟩)

/-- Decompose `mergeResults true` yielding `some res`. -/
private theorem mergeResultsTrue {T : Type 2} {merge} {res : T} {left right}
    (found : mergeResults true merge left right = .yield (some res)) :
    ∃ a b, left = .yield (some a) ∧ right () = .yield (some b) ∧ res = merge a b := by
  unfold mergeResults at found
  cases hL : left with
  | outOfFuel =>
    rw [hL] at found
    cases hR : right () with
    | outOfFuel => rw [hR] at found; cases found
    | yield optR => rw [hR] at found; cases optR <;> cases found
  | yield optL =>
    rw [hL] at found
    cases optL with
    | none => cases found
    | some a =>
      cases hR : right () with
      | outOfFuel => rw [hR] at found; cases found
      | yield optR =>
        rw [hR] at found
        cases optR with
        | none => cases found
        | some b => exact ⟨a, b, rfl, rfl, (Option.some.inj (Rec.Outcome.yield.inj found)).symm⟩

/-- Stripped semantic member type built from a projected compiler interval. -/
private abbrev memberSem (names : SlotMap) (target : Nat) (interval : CompilerTyp.MemberInterval) : SemTyp :=
  .closure .empty ⟨target, .TOnlyMember (stripTyp false names target (λ _ => none) interval.1)
    (stripTyp true names target (λ _ => none) interval.2), .empty⟩

/-- The interval merge function used inside `CompilerTyp.memberBounds`. -/
private abbrev memberMerge (union : Bool) (left right : CompilerTyp.MemberInterval) : CompilerTyp.MemberInterval :=
  if CompilerTyp.isBottomInterval left then (if union then right else left)
  else if CompilerTyp.isBottomInterval right then (if union then left else right)
  else (CompilerTyp.mergeTypes (!union) left.1 right.1, CompilerTyp.mergeTypes union left.2 right.2)

/-- A bottom interval strips to `{⊤..⊥}`, which is below any member interval. -/
private theorem bottomIntervalSub {interval other}
    (isBot : CompilerTyp.isBottomInterval interval = true) (ctx : NatBindings SemTyp) :
    Sub ctx (memberSem names target interval) (memberSem names target other) := by
  rcases interval with ⟨⟨lN, lVal, lCap⟩, ⟨uN, uVal, uCap⟩⟩
  unfold CompilerTyp.isBottomInterval at isBot
  cases lVal <;> try cases isBot
  cases uVal <;> try cases isBot
  dsimp only [memberSem]
  rw [stripTyp, stripTyp]
  exact .sub_mem (left := ⟨.empty, ⟨target, .TTop, .empty⟩, .TBot⟩)
    (right := ⟨.empty, ⟨target, stripTyp false names target (λ _ => none) other.1, .empty⟩,
      stripTyp true names target (λ _ => none) other.2⟩) (.sub_top _) (.sub_bot _)

/-- Combining two projected intervals with `memberMerge false` is sound for intersections. -/
private theorem memberMergeFalseSub {leftSem rightSem a b}
    (hLeft : Sub targetCtx leftSem (memberSem names target a))
    (hRight : Sub targetCtx rightSem (memberSem names target b)) :
    Sub targetCtx (.meet leftSem rightSem) (memberSem names target (memberMerge false a b)) := by
  unfold memberMerge
  cases hBot1 : CompilerTyp.isBottomInterval a
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hBot2 : CompilerTyp.isBottomInterval b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hLo : Sub targetCtx (stripped (ambientScope names target) false (CompilerTyp.mergeTypes true a.1 b.1))
          (.join (stripped (ambientScope names target) false a.1) (stripped (ambientScope names target) false b.1)) := by
        rw [strippedMergeTypes]
        exact .sub_or_open
      have hHi : Sub targetCtx
          (.meet (stripped (ambientScope names target) true a.2) (stripped (ambientScope names target) true b.2))
          (stripped (ambientScope names target) true (CompilerTyp.mergeTypes false a.2 b.2)) := by
        rw [strippedMergeTypes]
        exact .sub_and_close
      exact .sub_mem_meet
        (first := ⟨.empty, ⟨target, stripTyp false names target (λ _ => none) a.1, .empty⟩,
          stripTyp true names target (λ _ => none) a.2⟩)
        (second := ⟨.empty, ⟨target, stripTyp false names target (λ _ => none) b.1, .empty⟩,
          stripTyp true names target (λ _ => none) b.2⟩)
        (target := ⟨.empty, ⟨target, stripTyp false names target (λ _ => none) (CompilerTyp.mergeTypes true a.1 b.1), .empty⟩,
          stripTyp true names target (λ _ => none) (CompilerTyp.mergeTypes false a.2 b.2)⟩)
        hLeft hRight hLo hHi
    · simp only [↓reduceIte]
      exact .sub_and12 hRight
  · simp only [↓reduceIte]
    exact .sub_and11 hLeft

/-- Combining two projected intervals with `memberMerge true` is sound for unions. -/
private theorem memberMergeTrueSub {leftSem rightSem a b}
    (ok : ctxOk context targetCtx names target)
    (hLeft : Sub targetCtx leftSem (memberSem names target a))
    (hRight : Sub targetCtx rightSem (memberSem names target b)) :
    Sub targetCtx (.join leftSem rightSem) (memberSem names target (memberMerge true a b)) := by
  unfold memberMerge
  cases hBot1 : CompilerTyp.isBottomInterval a
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hBot2 : CompilerTyp.isBottomInterval b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hSubA : Sub targetCtx (memberSem names target a)
          (memberSem names target (CompilerTyp.mergeTypes false a.1 b.1, CompilerTyp.mergeTypes true a.2 b.2)) := by
        refine .sub_mem
          (left := ⟨.empty, ⟨target, stripTyp false names target (λ _ => none) a.1, .empty⟩,
            stripTyp true names target (λ _ => none) a.2⟩)
          (right := ⟨.empty, ⟨target, stripTyp false names target (λ _ => none) (CompilerTyp.mergeTypes false a.1 b.1), .empty⟩,
            stripTyp true names target (λ _ => none) (CompilerTyp.mergeTypes true a.2 b.2)⟩) ?_ ?_
        · change Sub targetCtx (stripped (ambientScope names target) false (CompilerTyp.mergeTypes false a.1 b.1))
            (stripped (ambientScope names target) false a.1)
          rw [strippedMergeTypes]
          exact .sub_trans .sub_and_open (.sub_and11 (strippedRefl ok false a.1))
        · change Sub targetCtx (stripped (ambientScope names target) true a.2)
            (stripped (ambientScope names target) true (CompilerTyp.mergeTypes true a.2 b.2))
          rw [strippedMergeTypes]
          exact .sub_trans (.sub_or21 (strippedRefl ok true a.2)) .sub_or_close
      have hSubB : Sub targetCtx (memberSem names target b)
          (memberSem names target (CompilerTyp.mergeTypes false a.1 b.1, CompilerTyp.mergeTypes true a.2 b.2)) := by
        refine .sub_mem
          (left := ⟨.empty, ⟨target, stripTyp false names target (λ _ => none) b.1, .empty⟩,
            stripTyp true names target (λ _ => none) b.2⟩)
          (right := ⟨.empty, ⟨target, stripTyp false names target (λ _ => none) (CompilerTyp.mergeTypes false a.1 b.1), .empty⟩,
            stripTyp true names target (λ _ => none) (CompilerTyp.mergeTypes true a.2 b.2)⟩) ?_ ?_
        · change Sub targetCtx (stripped (ambientScope names target) false (CompilerTyp.mergeTypes false a.1 b.1))
            (stripped (ambientScope names target) false b.1)
          rw [strippedMergeTypes]
          exact .sub_trans .sub_and_open (.sub_and12 (strippedRefl ok false b.1))
        · change Sub targetCtx (stripped (ambientScope names target) true b.2)
            (stripped (ambientScope names target) true (CompilerTyp.mergeTypes true a.2 b.2))
          rw [strippedMergeTypes]
          exact .sub_trans (.sub_or22 (strippedRefl ok true b.2)) .sub_or_close
      exact .sub_or1 (.sub_trans hLeft hSubA) (.sub_trans hRight hSubB)
    · simp only [↓reduceIte]
      exact .sub_or1 hLeft (.sub_trans hRight (bottomIntervalSub hBot2 targetCtx))
  · simp only [↓reduceIte]
    exact .sub_or1 (.sub_trans hLeft (bottomIntervalSub hBot1 targetCtx)) hRight

/-- `memberMerge` preserves `exactCaptures` and `uncapturedOk`. -/
private theorem memberMergeProps {union} {a b : CompilerTyp.MemberInterval}
    (aEx : exactCaptures a.1 ∧ exactCaptures a.2) (bEx : exactCaptures b.1 ∧ exactCaptures b.2) :
    (exactCaptures (memberMerge union a b).1 ∧ exactCaptures (memberMerge union a b).2) ∧
      ∀ (allowed : KeyPred) (_aOk : uncapturedOk allowed a.1 ∧ uncapturedOk allowed a.2)
        (_bOk : uncapturedOk allowed b.1 ∧ uncapturedOk allowed b.2),
        uncapturedOk allowed (memberMerge union a b).1 ∧ uncapturedOk allowed (memberMerge union a b).2 := by
  unfold memberMerge
  split
  · cases union <;> exact ⟨by assumption, λ _ aOk bOk => by assumption⟩
  · split
    · cases union <;> exact ⟨by assumption, λ _ aOk bOk => by assumption⟩
    · exact ⟨⟨exactCapturesMergeTypes aEx.1 bEx.1, exactCapturesMergeTypes aEx.2 bEx.2⟩,
        λ _ aOk bOk => ⟨uncapturedOkMergeTypes aOk.1 bOk.1, uncapturedOkMergeTypes aOk.2 bOk.2⟩⟩

/-- Use an inhabiting exact member to invert an outer bound into endpoint orderings. -/
private theorem stripMemberInhabit {outer interval witness}
    (hInh : Sub targetCtx (.closure .empty ⟨target, .TOnlyMember witness witness, .empty⟩) outer)
    (hMem : Sub targetCtx outer (memberSem names target interval)) :
    Sub targetCtx (.closure .empty ⟨target, witness, .empty⟩) (stripped (ambientScope names target) true interval.2) ∧
      Sub targetCtx (stripped (ambientScope names target) false interval.1) (.closure .empty ⟨target, witness, .empty⟩) := by
  let p : PureClosure := ⟨.empty, target, .val (.onlyTypeDef witness), .empty⟩
  have hasSelf : Has targetCtx p (MemberType.asType ⟨.empty, ⟨target, witness, .empty⟩, witness⟩) := .has_mem witness
  have hasInt : Has targetCtx p (MemberType.asType ⟨.empty,
      ⟨target, stripTyp false names target (λ _ => none) interval.1, .empty⟩,
      stripTyp true names target (λ _ => none) interval.2⟩) :=
    .has_sub hasSelf (.sub_trans hInh hMem)
  exact ⟨.sub_trans (.sub_sel2 hasSelf) (.sub_sel1 hasInt),
    .sub_trans (.sub_sel2 hasInt) (.sub_sel1 hasSelf)⟩

/-- Extract upper and lower endpoint subtyping from an exact-member projection via `Has.has_mem`. -/
private theorem stripMemberExtract {body interval}
    (ok : ctxOk context targetCtx names target)
    (sub : Sub targetCtx (memberSem names target (body, body)) (memberSem names target interval)) :
    let sc := ambientScope names target
    Sub targetCtx (stripped sc true body) (stripped sc true interval.2) ∧
      Sub targetCtx (stripped sc false interval.1) (stripped sc false body) := by
  let upBody : Typ target := stripTyp true names target (λ _ => none) body
  let dnBody : Typ target := stripTyp false names target (λ _ => none) body
  have subUp : Sub targetCtx (.closure .empty ⟨target, .TOnlyMember upBody upBody, .empty⟩)
      (memberSem names target (body, body)) :=
    .sub_mem (left := ⟨.empty, ⟨target, upBody, .empty⟩, upBody⟩)
      (right := ⟨.empty, ⟨target, dnBody, .empty⟩, upBody⟩)
      (strippedWiden ok body) (strippedRefl ok true body)
  have subDn : Sub targetCtx (.closure .empty ⟨target, .TOnlyMember dnBody dnBody, .empty⟩)
      (memberSem names target (body, body)) :=
    .sub_mem (left := ⟨.empty, ⟨target, dnBody, .empty⟩, dnBody⟩)
      (right := ⟨.empty, ⟨target, dnBody, .empty⟩, upBody⟩)
      (strippedRefl ok false body) (strippedWiden ok body)
  exact ⟨(stripMemberInhabit subUp sub).1, (stripMemberInhabit subDn sub).2⟩

end

/-- Soundness specification for `memberBounds` at a fixed fuel budget. -/
private abbrev memberBoundsSoundAt (fuel : Nat) : Prop :=
  ∀ {context targetCtx names target self bounds interval}
    (_ok : ctxOk context targetCtx names target) (_selfExact : exactCaptures self)
    (_boundsInCtx : allKeysInCtx context bounds)
    (_found : CompilerTyp.memberBounds self context bounds fuel = .yield (some interval)),
    Sub targetCtx (stripped (ambientScope names target) true self) (memberSem names target interval) ∧
      exactCaptures interval.1 ∧ exactCaptures interval.2 ∧
      ∀ (allowed : KeyPred) (_selfOk : uncapturedOk allowed self) (_ctxOk : contextUncapturedOk allowed context),
        uncapturedOk allowed interval.1 ∧ uncapturedOk allowed interval.2

/-- Soundness specification for `subtypeWith` at a fixed fuel budget. -/
private abbrev subtypeWithSoundAt (fuel : Nat) : Prop :=
  ∀ {context targetCtx names target left right scope bounds}
    (_ok : ctxOk context targetCtx names target) (_leftExact : exactCaptures left)
    (_rightExact : exactCaptures right) (_scopeInCtx : allKeysInCtx context scope)
    (_boundsInCtx : allKeysInCtx context bounds)
    (_accepted : CompilerTyp.subtypeWith left right context scope bounds fuel = .yield ⟨true⟩),
    Sub targetCtx (stripped (ambientScope names target) true left)
      (stripped (ambientScope names target) false right)

/-- Combined strong-induction invariant at one fuel budget. -/
private structure subtypeSoundAt (fuel : Nat) : Prop where
  memberBounds : memberBoundsSoundAt fuel
  subtypeWith : subtypeWithSoundAt fuel

section
variable {context targetCtx names target}

/-- Soundness of `withSelection` given `memberBounds` soundness at strictly smaller fuel. -/
private theorem withSelectionSound {T : Type 2} {captures bounds value absent res use alternatives}
    (ihMem : ∀ (k : Nat) (_lt : k < fuel), memberBoundsSoundAt k)
    (ok : ctxOk context targetCtx names target) (capExact : ExactCapturesBindings captures)
    (boundsInCtx : allKeysInCtx context bounds)
    (hAlt : ∀ (merge : (first : Rec.Outcome T) → (rest : (_unit : Unit) → Rec.Outcome T) → Rec.Outcome T)
      (_eq : alternatives = some merge) (a : Rec.Outcome T) (b : (_unit : Unit) → Rec.Outcome T)
      (_hit : merge a b = .yield res), a = .yield res ∨ b () = .yield res)
    (diff : absent ≠ res)
    (found : CompilerTyp.withSelection value captures context bounds absent use fuel alternatives = .yield res) :
    ∃ interval,
      exactCaptures interval.1 ∧ exactCaptures interval.2 ∧
      (∀ (allowed : KeyPred) (_selfOk : uncapturedOk allowed ⟨m, .TOnlySelection value, captures⟩)
        (_ctxOk : contextUncapturedOk allowed context),
        uncapturedOk allowed interval.1 ∧ uncapturedOk allowed interval.2) ∧
      Sub targetCtx (stripped (ambientScope names target) true ⟨m, .TOnlySelection value, captures⟩)
        (stripped (ambientScope names target) true interval.2) ∧
      Sub targetCtx (stripped (ambientScope names target) false interval.1)
        (stripped (ambientScope names target) false ⟨m, .TOnlySelection value, captures⟩) ∧
      use interval = .yield res := by
  cases fuel with
  | zero =>
    unfold CompilerTyp.withSelection at found
    cases found
  | succ k =>
    have hInherit : ∀ (owner : CompilerTyp) (_ownerExact : exactCaptures owner)
        (hStep : (match bounds, alternatives with
          | .set _ _ _, some merge =>
            merge (withResult (CompilerTyp.memberBounds owner context .empty k) absent use)
              (λ _ => withResult (CompilerTyp.memberBounds owner context bounds k) absent use)
          | _, _ => withResult (CompilerTyp.memberBounds owner context bounds k) absent use) = .yield res),
        ∃ cands interval, allKeysInCtx context cands ∧
          CompilerTyp.memberBounds owner context cands k = .yield (some interval) ∧ use interval = .yield res := by
      intro owner _ hStep
      cases hB : bounds with
      | empty =>
        rw [hB] at hStep
        obtain ⟨iv, hMb, hUse⟩ := withResultSome hStep diff
        exact ⟨.empty, iv, allKeysInCtxEmpty context, hMb, hUse⟩
      | set prev idx val =>
        cases hA : alternatives with
        | none =>
          rw [hB, hA] at hStep
          obtain ⟨iv, hMb, hUse⟩ := withResultSome hStep diff
          exact ⟨bounds, iv, boundsInCtx, by rwa [hB], hUse⟩
        | some merge =>
          rw [hB, hA] at hStep
          rcases hAlt merge hA _ _ hStep with h1 | h2
          · obtain ⟨iv, hMb, hUse⟩ := withResultSome h1 diff
            exact ⟨.empty, iv, allKeysInCtxEmpty context, hMb, hUse⟩
          · obtain ⟨iv, hMb, hUse⟩ := withResultSome h2 diff
            exact ⟨bounds, iv, boundsInCtx, by rwa [hB], hUse⟩
    unfold CompilerTyp.withSelection at found
    cases value with
    | val inner =>
      cases inner with
      | onlyTypeDef typ =>
        obtain ⟨cands, iv, hCands, hMb, hUse⟩ := hInherit ⟨m, .TOnlyMember typ typ, captures⟩ capExact found
        have memEx : exactCaptures ⟨m, .TOnlyMember typ typ, captures⟩ := capExact
        obtain ⟨hSub, hEx1, hEx2, hUncap⟩ := ihMem k (Nat.lt_succ_self k) ok memEx hCands hMb
        have hSub' : Sub targetCtx (memberSem names target (⟨m, typ, captures⟩, ⟨m, typ, captures⟩))
            (memberSem names target iv) := by
          simpa only [ambientScope, stripped, stripTyp, aliasCaptures, memberSem, Bool.not_true] using hSub
        obtain ⟨hUp, hDn⟩ := stripMemberExtract ok hSub'
        refine ⟨iv, hEx1, hEx2, λ allowed sOk cOk => hUncap allowed (uncapturedOkValue sOk) cOk, ?_, ?_, hUse⟩
        · simpa only [ambientScope, stripped, stripTyp] using hUp
        · simpa only [ambientScope, stripped, stripTyp] using hDn
      | lit _ => exact absurd (Rec.Outcome.yield.inj found) diff
      | fn _ _ => exact absurd (Rec.Outcome.yield.inj found) diff
      | fnPrimitive _ _ => exact absurd (Rec.Outcome.yield.inj found) diff
    | ref carrier under =>
      dsimp only at found
      cases hCap : captures.get under.sourceIndex.down with
      | some entry =>
        rw [hCap] at found
        obtain ⟨iv, hMb, hUse⟩ := withResultSome found diff
        obtain ⟨sourceScope, body, captured', rfl, capEx'⟩ := exactLookup capExact hCap
        have memEx : exactCaptures ⟨sourceScope, .TOnlyMember body body, captured'⟩ := capEx'
        obtain ⟨hSub, hEx1, hEx2, hUncap⟩ := ihMem k (Nat.lt_succ_self k) ok memEx (allKeysInCtxEmpty context) hMb
        have hSub' : Sub targetCtx
            (memberSem names target (⟨sourceScope, body, captured'⟩, ⟨sourceScope, body, captured'⟩))
            (memberSem names target iv) := by
          simpa only [ambientScope, stripped, stripTyp, aliasCaptures, memberSem, Bool.not_true] using hSub
        obtain ⟨hUp, hDn⟩ := stripMemberExtract ok hSub'
        refine ⟨iv, hEx1, hEx2, λ allowed sOk cOk => ?_, ?_, ?_, hUse⟩
        · unfold uncapturedOk at sOk
          exact hUncap allowed (sOk.2 _ _ hCap) cOk
        · dsimp only [ambientScope, stripped, aliasCaptures]
          rw [stripTyp]
          dsimp only
          rw [hCap]
          exact hUp
        · dsimp only [ambientScope, stripped, aliasCaptures]
          rw [stripTyp]
          dsimp only
          rw [hCap]
          exact hDn
      | none =>
        rw [hCap] at found
        cases hCtx : context.get under.sourceIndex.down with
        | none =>
          rw [hCtx] at found
          exact absurd (Rec.Outcome.yield.inj found) diff
        | some entry =>
          rw [hCtx] at found
          have entryEx := ok.exact _ _ hCtx
          obtain ⟨cands, iv, hCands, hMb, hUse⟩ := hInherit entry entryEx found
          obtain ⟨hSub, hEx1, hEx2, hUncap⟩ := ihMem k (Nat.lt_succ_self k) ok entryEx hCands hMb
          obtain ⟨slot, sem, hN, hFits, hSem, hSemSub⟩ := ok.named _ _ hCtx
          obtain ⟨refUnder, refFound, refSlot⟩ := referenceFound hFits
          let p : PureClosure := ⟨.empty, target, .ref (P' := SerialParams slot) .only refUnder, .empty⟩
          have hasVar : Has targetCtx p sem := .has_var refSlot rfl rfl hSem
          have hasInt : Has targetCtx p (MemberType.asType ⟨.empty,
              ⟨target, stripTyp false names target (λ _ => none) iv.1, .empty⟩,
              stripTyp true names target (λ _ => none) iv.2⟩) :=
            .has_sub hasVar (.sub_trans hSemSub hSub)
          refine ⟨iv, hEx1, hEx2, λ allowed _ cOk => hUncap allowed (cOk _ _ hCtx) cOk, ?_, ?_, hUse⟩
          · dsimp only [ambientScope, stripped, aliasCaptures]
            rw [stripTyp]
            dsimp only
            rw [hCap, hN, stripRefFound refFound]
            exact .sub_sel1 hasInt
          · dsimp only [ambientScope, stripped, aliasCaptures]
            rw [stripTyp]
            dsimp only
            rw [hCap, hN, stripRefFound refFound]
            exact .sub_sel2 hasInt

/-- Soundness of `viaBounds.emit` for any predicate preserved by `empty`, `.outOfFuel`, `merge`, and `use`. -/
private theorem emitSound {T : Type 2} {empty merge use declared remaining}
    {P : (outcome : Rec.Outcome T) → Prop}
    (ih : ∀ (k : Nat) (_le : k ≤ fuel), subtypeSoundAt k)
    (ok : ctxOk context targetCtx names target)
    (remInCtx : allKeysInCtx context remaining)
    (hEmpty : P (.yield empty)) (hOut : P .outOfFuel)
    (hMerge : ∀ (a : Rec.Outcome T) (b : (_unit : Unit) → Rec.Outcome T) (_pa : P a) (_pb : P (b ())), P (merge a b))
    (hUse : ∀ (lower upper : CompilerTyp) (_lEx : exactCaptures lower) (_uEx : exactCaptures upper)
      (_uncap : ∀ (allowed : KeyPred) (_ctxOk : contextUncapturedOk allowed context),
        uncapturedOk allowed lower ∧ uncapturedOk allowed upper)
      (_sub : Sub targetCtx (stripped (ambientScope names target) false lower)
        (stripped (ambientScope names target) true upper)),
      P (use lower upper remaining))
    {depth} (depthLe : depth ≤ fuel) {lower upper}
    (lEx : exactCaptures lower) (uEx : exactCaptures upper)
    (luUncap : ∀ (allowed : KeyPred) (_ctxOk : contextUncapturedOk allowed context),
      uncapturedOk allowed lower ∧ uncapturedOk allowed upper)
    (hLU : Sub targetCtx (stripped (ambientScope names target) false lower)
      (stripped (ambientScope names target) true upper)) :
    P (CompilerTyp.viaBounds.emit context empty merge use declared remaining lower upper depth) := by
  induction depth generalizing lower upper with
  | zero =>
    unfold CompilerTyp.viaBounds.emit
    exact hOut
  | succ d ihDepth =>
    have dLe : d ≤ fuel := Nat.le_of_succ_le depthLe
    unfold CompilerTyp.viaBounds.emit
    split
    · exact hEmpty
    · exact hEmpty
    · dsimp only
      have hDirect : P (use lower upper remaining) := hUse lower upper lEx uEx luUncap hLU
      cases declared
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply hMerge _ _ hDirect
        dsimp only [Rec.Outcome.flatMap]
        cases hGood : CompilerTyp.subtypeWith lower upper context .empty .empty d with
        | outOfFuel => exact hOut
        | yield good =>
          cases hGoodVal : good.down
          · simp only [hGoodVal, Bool.false_eq_true, ↓reduceIte]
            unfold withResult
            dsimp only [Rec.Outcome.flatMap]
            cases hMb1 : CompilerTyp.memberBounds lower context remaining d with
            | outOfFuel => exact hOut
            | yield opt1 =>
              dsimp only
              cases opt1 with
              | none => exact hEmpty
              | some iv1 =>
                dsimp only [Option.elim]
                rcases iv1 with ⟨l₁, u₁⟩
                obtain ⟨_, l₁Ex, u₁Ex, hUncap1⟩ := (ih d dLe).memberBounds ok lEx remInCtx hMb1
                cases hMb2 : CompilerTyp.memberBounds upper context remaining d with
                | outOfFuel => exact hOut
                | yield opt2 =>
                  dsimp only
                  cases opt2 with
                  | none => exact hEmpty
                  | some iv2 =>
                    dsimp only [Option.elim]
                    rcases iv2 with ⟨l₂, u₂⟩
                    obtain ⟨hMem2, l₂Ex, u₂Ex, hUncap2⟩ := (ih d dLe).memberBounds ok uEx remInCtx hMb2
                    cases hCons : CompilerTyp.subtypeWith l₁ u₁ context remaining remaining d with
                    | outOfFuel => exact hOut
                    | yield cons =>
                      dsimp only
                      cases hConsVal : cons.down
                      · simp only [Bool.not_false, ↓reduceIte]
                        exact hEmpty
                      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                        have hConsSub : Sub targetCtx (stripped (ambientScope names target) true l₁)
                            (stripped (ambientScope names target) false u₁) :=
                          (ih d dLe).subtypeWith ok l₁Ex u₁Ex remInCtx remInCtx
                            (by cases cons; cases hConsVal; exact hCons)
                        have hUncap1' : ∀ (allowed : KeyPred) (_ctxOk : contextUncapturedOk allowed context),
                            uncapturedOk allowed l₁ ∧ uncapturedOk allowed u₁ :=
                          λ allowed cOk => hUncap1 allowed (luUncap allowed cOk).1 cOk
                        have hUncap2' : ∀ (allowed : KeyPred) (_ctxOk : contextUncapturedOk allowed context),
                            uncapturedOk allowed l₂ ∧ uncapturedOk allowed u₂ :=
                          λ allowed cOk => hUncap2 allowed (luUncap allowed cOk).2 cOk
                        have hInvert : ∀ (witness : CompilerTyp) (up : Bool) (_wEx : exactCaptures witness)
                            (_hMemCase : ∀ {m'} {a b : Typ m'} {cap : NatBindings CompilerTyp}
                              (_eq : lower = ⟨m', .TOnlyMember a b, cap⟩),
                              Sub targetCtx (.closure .empty ⟨target,
                                .TOnlyMember (stripTyp up names target (λ _ => none) witness)
                                  (stripTyp up names target (λ _ => none) witness), .empty⟩)
                                (stripped (ambientScope names target) false lower))
                            (next : Rec.Outcome T)
                            (_hNext : Sub targetCtx (.closure .empty ⟨target, stripTyp up names target (λ _ => none) witness, .empty⟩)
                                (stripped (ambientScope names target) true u₂) ∧
                              Sub targetCtx (stripped (ambientScope names target) false l₂)
                                (.closure .empty ⟨target, stripTyp up names target (λ _ => none) witness, .empty⟩) →
                              P next),
                            P ((match lower.value with
                              | .TOnlyMember _ _ => (.yield ⟨true⟩ : Rec.Outcome CompilerTyp.Subtyping)
                              | _ => CompilerTyp.subtypeWith (CompilerTyp.exactMember witness) lower context remaining remaining d).flatMap
                              (λ accepted => if accepted.down then next else .yield empty)) := by
                          intro witness up wEx hMemCase next hNext
                          cases hLowerVal : lower.value with
                          | TOnlyMember a b =>
                            dsimp only [Rec.Outcome.flatMap, ↓reduceIte]
                            have hLowEq : lower = ⟨lower.n, .TOnlyMember a b, lower.captured⟩ := by
                              rcases lower with ⟨lowN, lowV, lowCap⟩
                              dsimp only at hLowerVal ⊢
                              rw [hLowerVal]
                            exact hNext (stripMemberInhabit (hMemCase hLowEq) (.sub_trans hLU hMem2))
                          | _ =>
                            dsimp only [Rec.Outcome.flatMap]
                            cases hAcc : CompilerTyp.subtypeWith (CompilerTyp.exactMember witness) lower context remaining remaining d with
                            | outOfFuel => exact hOut
                            | yield acc =>
                              cases hAccVal : acc.down
                              · simp only [hAccVal, Bool.false_eq_true, ↓reduceIte]
                                exact hEmpty
                              · simp only [hAccVal, ↓reduceIte]
                                have hAccSub := (ih d dLe).subtypeWith ok (exactCapturesValue wEx) lEx remInCtx remInCtx
                                  (by cases acc; cases hAccVal; exact hAcc)
                                have hAccSub' : Sub targetCtx
                                    (MemberType.asType ⟨.empty,
                                      ⟨target, stripTyp false names target (λ _ => none) witness, .empty⟩,
                                      stripTyp true names target (λ _ => none) witness⟩)
                                    (stripped (ambientScope names target) false lower) := by
                                  rcases witness with ⟨wN, wV, wC⟩
                                  simpa only [ambientScope, stripped, stripTyp, aliasCaptures, CompilerTyp.exactMember,
                                    MemberType.asType, Bool.not_true] using hAccSub
                                have hInh : Sub targetCtx
                                    (.closure .empty ⟨target, .TOnlyMember
                                      (stripTyp up names target (λ _ => none) witness)
                                      (stripTyp up names target (λ _ => none) witness), .empty⟩)
                                    (stripped (ambientScope names target) false lower) := by
                                  cases up
                                  · exact .sub_trans (.sub_mem
                                      (left := ⟨.empty, ⟨target, stripTyp false names target (λ _ => none) witness, .empty⟩,
                                        stripTyp false names target (λ _ => none) witness⟩)
                                      (right := ⟨.empty, ⟨target, stripTyp false names target (λ _ => none) witness, .empty⟩,
                                        stripTyp true names target (λ _ => none) witness⟩)
                                      (strippedRefl ok false witness) (strippedWiden ok witness)) hAccSub'
                                  · exact .sub_trans (.sub_mem
                                      (left := ⟨.empty, ⟨target, stripTyp true names target (λ _ => none) witness, .empty⟩,
                                        stripTyp true names target (λ _ => none) witness⟩)
                                      (right := ⟨.empty, ⟨target, stripTyp false names target (λ _ => none) witness, .empty⟩,
                                        stripTyp true names target (λ _ => none) witness⟩)
                                      (strippedWiden ok witness) (strippedRefl ok true witness)) hAccSub'
                                exact hNext (stripMemberInhabit hInh (.sub_trans hLU hMem2))
                        apply hMerge
                        · exact hInvert u₁ false u₁Ex (λ hLowEq => by
                            have hMb1' := hMb1; rw [hLowEq] at hMb1'
                            obtain ⟨hTightL, hTightU⟩ := memberBoundsTightens ok hMb1'
                            rw [hLowEq]
                            dsimp only [ambientScope, stripped, aliasCaptures]
                            rw [stripTyp]
                            exact .sub_mem
                              (left := ⟨.empty, ⟨target, stripTyp false names target (λ _ => none) u₁, .empty⟩,
                                stripTyp false names target (λ _ => none) u₁⟩)
                              (right := ⟨.empty, ⟨target, stripTyp true names target (λ _ => none) ⟨_, _, _⟩, .empty⟩,
                                stripTyp false names target (λ _ => none) ⟨_, _, _⟩⟩)
                              (.sub_trans hTightL hConsSub) hTightU) _
                            (λ hSub => ihDepth dLe u₁Ex u₂Ex
                              (λ allowed cOk => ⟨(hUncap1' allowed cOk).2, (hUncap2' allowed cOk).2⟩) hSub.1)
                        · exact hInvert l₁ true l₁Ex (λ hLowEq => by
                            have hMb1' := hMb1; rw [hLowEq] at hMb1'
                            obtain ⟨hTightL, hTightU⟩ := memberBoundsTightens ok hMb1'
                            rw [hLowEq]
                            dsimp only [ambientScope, stripped, aliasCaptures]
                            rw [stripTyp]
                            exact .sub_mem
                              (left := ⟨.empty, ⟨target, stripTyp true names target (λ _ => none) l₁, .empty⟩,
                                stripTyp true names target (λ _ => none) l₁⟩)
                              (right := ⟨.empty, ⟨target, stripTyp true names target (λ _ => none) ⟨_, _, _⟩, .empty⟩,
                                stripTyp false names target (λ _ => none) ⟨_, _, _⟩⟩)
                              hTightL (.sub_trans hConsSub hTightU)) _
                            (λ hSub => ihDepth dLe l₂Ex l₁Ex
                              (λ allowed cOk => ⟨(hUncap2' allowed cOk).1, (hUncap1' allowed cOk).1⟩) hSub.2)
          · simp only [hGoodVal, ↓reduceIte]
            exact hEmpty
      · simp only [↓reduceIte]
        exact hDirect

/-- Soundness of `viaBounds` across all candidate bindings in `context`. -/
private theorem viaBoundsSound {T : Type 2} {bounds empty merge use declared}
    {P : (outcome : Rec.Outcome T) → Prop}
    (ih : ∀ (k : Nat) (_le : k ≤ fuel), subtypeSoundAt k)
    (ok : ctxOk context targetCtx names target)
    (boundsInCtx : allKeysInCtx context bounds)
    (hEmpty : P (.yield empty)) (hOut : P .outOfFuel)
    (hMerge : ∀ (a : Rec.Outcome T) (b : (_unit : Unit) → Rec.Outcome T) (_pa : P a) (_pb : P (b ())), P (merge a b))
    (hUse : ∀ (lower upper : CompilerTyp) (remaining : NatBindings CompilerTyp)
      (_lEx : exactCaptures lower) (_uEx : exactCaptures upper) (_remInCtx : allKeysInCtx context remaining)
      (_uncap : ∀ (allowed : KeyPred) (_ctxOk : contextUncapturedOk allowed context),
        uncapturedOk allowed lower ∧ uncapturedOk allowed upper)
      (_sub : Sub targetCtx (stripped (ambientScope names target) false lower)
        (stripped (ambientScope names target) true upper)),
      P (use lower upper remaining))
    {candidates} (candsInCtx : allKeysInCtx context candidates) :
    P (CompilerTyp.viaBounds context bounds empty merge use fuel declared candidates) := by
  induction candidates with
  | empty =>
    unfold CompilerTyp.viaBounds
    exact hEmpty
  | set previous index entry ihCands =>
    unfold CompilerTyp.viaBounds
    dsimp only
    have hPrevInCtx : allKeysInCtx context previous := by
      intro i e found
      by_cases same : index = i
      · subst i
        exact candsInCtx index entry (by simp [NatBindings.get])
      · exact candsInCtx i e (by simpa only [NatBindings.get, ite_eq_right same] using found)
    have hRemInCtx : allKeysInCtx context (CompilerTyp.without bounds index) :=
      λ i e found => boundsInCtx i e (withoutLookup found).2
    have hAvailInCtx : allKeysInCtx context (if declared then .empty else CompilerTyp.without bounds index) := by
      cases declared
      · exact hRemInCtx
      · exact allKeysInCtxEmpty context
    obtain ⟨ctxEntry, hCtx⟩ := candsInCtx index entry (by simp [NatBindings.get])
    have hTypEq : (context index).getD entry = ctxEntry := by rw [hCtx]; rfl
    apply hMerge
    · rw [hTypEq]
      unfold withResult
      cases hMb : CompilerTyp.memberBounds ctxEntry context
          (if declared then .empty else CompilerTyp.without bounds index) fuel with
      | outOfFuel => exact hOut
      | yield opt =>
        cases opt with
        | none => exact hEmpty
        | some iv =>
          rcases iv with ⟨lower, upper⟩
          have ctxEx := ok.exact index ctxEntry hCtx
          obtain ⟨hSub, lEx, uEx, hUncap⟩ := (ih fuel (Nat.le_refl _)).memberBounds ok ctxEx hAvailInCtx hMb
          obtain ⟨slot, sem, hN, hFits, hSem, hSemSub⟩ := ok.named index ctxEntry hCtx
          obtain ⟨refUnder, _, refSlot⟩ := referenceFound hFits
          let p : PureClosure := ⟨.empty, target, .ref (P' := SerialParams slot) .only refUnder, .empty⟩
          have hasInt : Has targetCtx p (MemberType.asType ⟨.empty,
              ⟨target, stripTyp false names target (λ _ => none) lower, .empty⟩,
              stripTyp true names target (λ _ => none) upper⟩) :=
            .has_sub (.has_var refSlot rfl rfl hSem) (.sub_trans hSemSub hSub)
          have hLU : Sub targetCtx (stripped (ambientScope names target) false lower)
              (stripped (ambientScope names target) true upper) :=
            .sub_trans (.sub_sel2 hasInt) (.sub_sel1 hasInt)
          exact emitSound ih ok hRemInCtx hEmpty hOut hMerge
            (λ l u lE uE un hS => hUse l u (CompilerTyp.without bounds index) lE uE hRemInCtx un hS)
            (Nat.le_refl fuel) lEx uEx (λ allowed cOk => hUncap allowed (cOk index ctxEntry hCtx) cOk) hLU
    · exact ihCands hPrevInCtx

/-- Soundness of `splitLattice` in both source-union (`union = true`) and target-intersection (`union = false`) modes. -/
private theorem splitLatticeSound {bounds union check self}
    (ihMem : ∀ (k : Nat) (_lt : k < fuel), memberBoundsSoundAt k)
    (ok : ctxOk context targetCtx names target) (boundsInCtx : allKeysInCtx context bounds)
    (selfExact : exactCaptures self)
    (accepted : CompilerTyp.splitLattice self context bounds union check fuel = .yield ⟨true⟩) :
    match union with
    | true =>
      ∀ (other targetSem : SemTyp) (_otherRefl : Sub targetCtx other other)
        (_hCheck : ∀ (l r : CompilerTyp) (_lEx : exactCaptures l) (_rEx : exactCaptures r)
          (_hit : check l r = .yield ⟨true⟩),
          Sub targetCtx (.meet other (.join (stripped (ambientScope names target) true l)
            (stripped (ambientScope names target) true r))) targetSem),
        Sub targetCtx (.meet other (stripped (ambientScope names target) true self)) targetSem
    | false =>
      ∀ (sourceSem other : SemTyp) (_otherRefl : Sub targetCtx other other)
        (_hCheck : ∀ (l r : CompilerTyp) (_lEx : exactCaptures l) (_rEx : exactCaptures r)
          (_hit : check l r = .yield ⟨true⟩),
          Sub targetCtx sourceSem (.join other (.meet (stripped (ambientScope names target) false l)
            (stripped (ambientScope names target) false r)))),
        Sub targetCtx sourceSem (.join other (stripped (ambientScope names target) false self)) := by
  induction fuel generalizing self check with
  | zero =>
    unfold CompilerTyp.splitLattice at accepted
    cases accepted
  | succ k ihSplit =>
    have ihMemK : ∀ (j : Nat) (_lt : j < k), memberBoundsSoundAt j :=
      λ j lt => ihMem j (Nat.lt_succ_of_lt lt)
    unfold CompilerTyp.splitLattice at accepted
    rcases self with ⟨sN, sVal, sCap⟩
    cases sVal with
    | TOr left right =>
      cases union with
      | true =>
        intro other targetSem otherRefl hCheck
        simp only [beq_self_eq_true, ↓reduceIte] at accepted
        have hSub := hCheck ⟨sN, left, sCap⟩ ⟨sN, right, sCap⟩ selfExact selfExact accepted
        have hOpen : Sub targetCtx (.meet other (stripped (ambientScope names target) true ⟨sN, .TOr left right, sCap⟩))
            (.meet other (.join (stripped (ambientScope names target) true ⟨sN, left, sCap⟩)
              (stripped (ambientScope names target) true ⟨sN, right, sCap⟩))) := by
          refine .sub_and2 (.sub_and11 otherRefl) (.sub_and12 ?_)
          dsimp only [ambientScope, stripped, aliasCaptures]
          rw [stripTyp]
          exact .sub_or_open
        exact .sub_trans hOpen hSub
      | false =>
        intro sourceSem other otherRefl hCheck
        simp only [BEq.beq, decide_false, Bool.false_eq_true, ↓reduceIte] at accepted
        have hDistStep : ∀ (splitPart keepPart : Typ sN)
            (_hRun : CompilerTyp.splitLattice ⟨sN, splitPart, sCap⟩ context bounds false
              (λ first second => check (CompilerTyp.mergeTypes true first ⟨sN, keepPart, sCap⟩)
                (CompilerTyp.mergeTypes true second ⟨sN, keepPart, sCap⟩)) k = .yield ⟨true⟩)
            (_hClose : Sub targetCtx
              (.join (.join other (stripped (ambientScope names target) false ⟨sN, keepPart, sCap⟩))
                (stripped (ambientScope names target) false ⟨sN, splitPart, sCap⟩))
              (.join other (stripped (ambientScope names target) false ⟨sN, .TOr left right, sCap⟩))),
            Sub targetCtx sourceSem (.join other (stripped (ambientScope names target) false ⟨sN, .TOr left right, sCap⟩)) := by
          intro splitPart keepPart hRun hClose
          have hKeepRefl := strippedRefl ok false ⟨sN, keepPart, sCap⟩
          have hOther' : Sub targetCtx (.join other (stripped (ambientScope names target) false ⟨sN, keepPart, sCap⟩))
              (.join other (stripped (ambientScope names target) false ⟨sN, keepPart, sCap⟩)) :=
            .sub_or1 (.sub_or21 otherRefl) (.sub_or22 hKeepRefl)
          have hSub := ihSplit ihMemK (exactCapturesValue selfExact) hRun sourceSem
            (.join other (stripped (ambientScope names target) false ⟨sN, keepPart, sCap⟩)) hOther' (λ f s fEx sEx hit => by
              have hC := hCheck _ _ (exactCapturesMergeTypes fEx (exactCapturesValue selfExact))
                (exactCapturesMergeTypes sEx (exactCapturesValue selfExact)) hit
              have hFRefl := strippedRefl ok false f
              have hSRefl := strippedRefl ok false s
              have hDist : Sub targetCtx
                  (.meet (stripped (ambientScope names target) false (CompilerTyp.mergeTypes true f ⟨sN, keepPart, sCap⟩))
                    (stripped (ambientScope names target) false (CompilerTyp.mergeTypes true s ⟨sN, keepPart, sCap⟩)))
                  (.join (.meet (stripped (ambientScope names target) false f)
                    (stripped (ambientScope names target) false s))
                    (stripped (ambientScope names target) false ⟨sN, keepPart, sCap⟩)) := by
                rw [strippedMergeTypes, strippedMergeTypes]
                exact .sub_trans (.sub_and2 (.sub_and11 .sub_or_open) (.sub_and12 .sub_or_open))
                  (subDistributeJoin hFRefl hSRefl hKeepRefl)
              have hRearr : Sub targetCtx
                  (.join other (.join (.meet (stripped (ambientScope names target) false f)
                    (stripped (ambientScope names target) false s))
                    (stripped (ambientScope names target) false ⟨sN, keepPart, sCap⟩)))
                  (.join (.join other (stripped (ambientScope names target) false ⟨sN, keepPart, sCap⟩))
                    (.meet (stripped (ambientScope names target) false f)
                      (stripped (ambientScope names target) false s))) :=
                .sub_or1 (.sub_or21 (.sub_or21 otherRefl))
                  (.sub_or1 (.sub_or22 (.sub_and2 (.sub_and11 hFRefl) (.sub_and12 hSRefl)))
                    (.sub_or21 (.sub_or22 hKeepRefl)))
              exact .sub_trans hC (.sub_trans (.sub_or1 (.sub_or21 otherRefl) (.sub_or22 hDist)) hRearr))
          exact .sub_trans hSub hClose
        rcases combineTrue accepted with hL | hR
        · exact hDistStep left right hL (by
            dsimp only [ambientScope, stripped, aliasCaptures]
            rw [stripTyp]
            exact .sub_or1 (.sub_or1 (.sub_or21 otherRefl)
                (.sub_or22 (.sub_trans (.sub_or22 (strippedRefl ok false ⟨sN, right, sCap⟩)) .sub_or_close)))
              (.sub_or22 (.sub_trans (.sub_or21 (strippedRefl ok false ⟨sN, left, sCap⟩)) .sub_or_close)))
        · exact hDistStep right left hR (by
            dsimp only [ambientScope, stripped, aliasCaptures]
            rw [stripTyp]
            exact .sub_or1 (.sub_or1 (.sub_or21 otherRefl)
                (.sub_or22 (.sub_trans (.sub_or21 (strippedRefl ok false ⟨sN, left, sCap⟩)) .sub_or_close)))
              (.sub_or22 (.sub_trans (.sub_or22 (strippedRefl ok false ⟨sN, right, sCap⟩)) .sub_or_close)))
    | TAnd left right =>
      cases union with
      | false =>
        intro sourceSem other otherRefl hCheck
        simp only [beq_self_eq_true, ↓reduceIte] at accepted
        have hSub := hCheck ⟨sN, left, sCap⟩ ⟨sN, right, sCap⟩ (exactCapturesValue selfExact) (exactCapturesValue selfExact) accepted
        have hClose : Sub targetCtx
            (.join other (.meet (stripped (ambientScope names target) false ⟨sN, left, sCap⟩)
              (stripped (ambientScope names target) false ⟨sN, right, sCap⟩)))
            (.join other (stripped (ambientScope names target) false ⟨sN, .TAnd left right, sCap⟩)) := by
          refine .sub_or1 (.sub_or21 otherRefl) (.sub_or22 ?_)
          dsimp only [ambientScope, stripped, aliasCaptures]
          rw [stripTyp]
          exact .sub_and_close
        exact .sub_trans hSub hClose
      | true =>
        intro other targetSem otherRefl hCheck
        simp only [BEq.beq, Bool.true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at accepted
        have hDistStep : ∀ (splitPart keepPart : Typ sN)
            (_hRun : CompilerTyp.splitLattice ⟨sN, splitPart, sCap⟩ context bounds true
              (λ first second => check (CompilerTyp.mergeTypes false first ⟨sN, keepPart, sCap⟩)
                (CompilerTyp.mergeTypes false second ⟨sN, keepPart, sCap⟩)) k = .yield ⟨true⟩)
            (_hOpen : Sub targetCtx
              (.meet other (stripped (ambientScope names target) true ⟨sN, .TAnd left right, sCap⟩))
              (.meet (.meet other (stripped (ambientScope names target) true ⟨sN, keepPart, sCap⟩))
                (stripped (ambientScope names target) true ⟨sN, splitPart, sCap⟩))),
            Sub targetCtx (.meet other (stripped (ambientScope names target) true ⟨sN, .TAnd left right, sCap⟩)) targetSem := by
          intro splitPart keepPart hRun hOpen
          have hKeepRefl := strippedRefl ok true ⟨sN, keepPart, sCap⟩
          have hOther' : Sub targetCtx (.meet other (stripped (ambientScope names target) true ⟨sN, keepPart, sCap⟩))
              (.meet other (stripped (ambientScope names target) true ⟨sN, keepPart, sCap⟩)) :=
            .sub_and2 (.sub_and11 otherRefl) (.sub_and12 hKeepRefl)
          have hSub := ihSplit ihMemK (exactCapturesValue selfExact) hRun
            (.meet other (stripped (ambientScope names target) true ⟨sN, keepPart, sCap⟩)) targetSem hOther' (λ f s fEx sEx hit => by
              have hC := hCheck _ _ (exactCapturesMergeTypes fEx (exactCapturesValue selfExact))
                (exactCapturesMergeTypes sEx (exactCapturesValue selfExact)) hit
              have hFRefl := strippedRefl ok true f
              have hSRefl := strippedRefl ok true s
              have hDist : Sub targetCtx
                  (.meet (.meet other (stripped (ambientScope names target) true ⟨sN, keepPart, sCap⟩))
                    (.join (stripped (ambientScope names target) true f) (stripped (ambientScope names target) true s)))
                  (.join (.meet (.meet other (stripped (ambientScope names target) true ⟨sN, keepPart, sCap⟩))
                      (stripped (ambientScope names target) true f))
                    (.meet (.meet other (stripped (ambientScope names target) true ⟨sN, keepPart, sCap⟩))
                      (stripped (ambientScope names target) true s))) :=
                .sub_or_elim _ _ _
              have hPack : Sub targetCtx
                  (.join (.meet (.meet other (stripped (ambientScope names target) true ⟨sN, keepPart, sCap⟩))
                    (stripped (ambientScope names target) true f))
                    (.meet (.meet other (stripped (ambientScope names target) true ⟨sN, keepPart, sCap⟩))
                      (stripped (ambientScope names target) true s)))
                  (.meet other (.join
                    (stripped (ambientScope names target) true (CompilerTyp.mergeTypes false f ⟨sN, keepPart, sCap⟩))
                    (stripped (ambientScope names target) true (CompilerTyp.mergeTypes false s ⟨sN, keepPart, sCap⟩)))) := by
                rw [strippedMergeTypes, strippedMergeTypes]
                exact .sub_and2
                  (.sub_or1 (.sub_and11 (.sub_and11 otherRefl)) (.sub_and11 (.sub_and11 otherRefl)))
                  (.sub_or1
                    (.sub_or21 (.sub_trans (.sub_and2 (.sub_and12 hFRefl) (.sub_and11 (.sub_and12 hKeepRefl))) .sub_and_close))
                    (.sub_or22 (.sub_trans (.sub_and2 (.sub_and12 hSRefl) (.sub_and11 (.sub_and12 hKeepRefl))) .sub_and_close)))
              exact .sub_trans hDist (.sub_trans hPack hC))
          exact .sub_trans hOpen hSub
        rcases combineTrue accepted with hL | hR
        · exact hDistStep left right hL (by
            dsimp only [ambientScope, stripped, aliasCaptures]
            rw [stripTyp]
            exact .sub_and2
              (.sub_and2 (.sub_and11 otherRefl)
                (.sub_and12 (.sub_trans .sub_and_open (.sub_and12 (strippedRefl ok true ⟨sN, right, sCap⟩)))))
              (.sub_and12 (.sub_trans .sub_and_open (.sub_and11 (strippedRefl ok true ⟨sN, left, sCap⟩)))))
        · exact hDistStep right left hR (by
            dsimp only [ambientScope, stripped, aliasCaptures]
            rw [stripTyp]
            exact .sub_and2
              (.sub_and2 (.sub_and11 otherRefl)
                (.sub_and12 (.sub_trans .sub_and_open (.sub_and11 (strippedRefl ok true ⟨sN, left, sCap⟩)))))
              (.sub_and12 (.sub_trans .sub_and_open (.sub_and12 (strippedRefl ok true ⟨sN, right, sCap⟩)))))
    | TOnlySelection value =>
      obtain ⟨iv, lEx, uEx, _, hUp, hDn, hUse⟩ := withSelectionSound ihMemK ok selfExact boundsInCtx
        (λ _ eq _ _ hit => by cases Option.some.inj eq; exact combineTrue hit)
        (by intro h; cases h) accepted
      cases union with
      | true =>
        intro other targetSem otherRefl hCheck
        have hSub := ihSplit ihMemK uEx hUse other targetSem otherRefl hCheck
        exact .sub_trans (.sub_and2 (.sub_and11 otherRefl) (.sub_and12 hUp)) hSub
      | false =>
        intro sourceSem other otherRefl hCheck
        have hSub := ihSplit ihMemK lEx hUse sourceSem other otherRefl hCheck
        exact .sub_trans hSub (.sub_or1 (.sub_or21 otherRefl) (.sub_or22 hDn))
    | TTop => cases accepted
    | TBot => cases accepted
    | TLit => cases accepted
    | TOnlyMember _ _ => cases accepted
    | TFn _ _ => cases accepted

/-- Soundness of `applyFnType` with empty bounds as used in `compareFunction`. -/
private theorem applyFnTypeSound {fresh inputTyp self body}
    {accept : (domain : CompilerTyp) → Rec.Outcome CompilerTyp.Subtyping}
    (ihMem : ∀ (k : Nat) (_lt : k < fuel), memberBoundsSoundAt k)
    (ok : ctxOk context targetCtx names target)
    (ctxBelow : contextUncapturedOk (λ key => key < fresh) context)
    (hAccept : ∀ (domain : CompilerTyp) (_dEx : exactCaptures domain)
      (_hit : accept domain = .yield ⟨true⟩),
      Sub targetCtx (stripped (ambientScope names target) true inputTyp)
        (stripped (ambientScope names target) false domain))
    (selfExact : exactCaptures self)
    (selfBelow : uncapturedOk (λ key => key < fresh) self)
    (found : CompilerTyp.applyFnType self context .empty
      (λ domain out => (accept domain).map (λ acc => if acc.down then some (CompilerTyp.instantiate out (CompilerTyp.memberAlias fresh)) else none))
      CompilerTyp.mergeTypes ⟨0, .TBot, .empty⟩ fuel = .yield (some body)) :
    Sub targetCtx (stripped (ambientScope names target) true self)
      (bodyFn names target fresh inputTyp body).asType ∧ exactCaptures body := by
  unfold CompilerTyp.applyFnType at found
  induction fuel generalizing self body with
  | zero =>
    unfold CompilerTyp.project at found
    cases found
  | succ k ihApp =>
    have ihMemK : ∀ (j : Nat) (_lt : j < k), memberBoundsSoundAt j :=
      λ j lt => ihMem j (Nat.lt_succ_of_lt lt)
    unfold CompilerTyp.project at found
    simp only [Rec.Outcome.flatMap, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at found
    rcases mergeResultsFalse found with hDirect | h2 | ⟨_, _, _, h2, _⟩
    · rcases self with ⟨sN, sVal, sCap⟩
      cases sVal with
      | TBot =>
        cases Option.some.inj (Rec.Outcome.yield.inj hDirect)
        exact ⟨by dsimp only [ambientScope, stripped, aliasCaptures]; rw [stripTyp]; exact .sub_bot _, .empty⟩
      | TFn dom out =>
        dsimp only [Rec.Outcome.map] at hDirect
        cases hAcc : accept ⟨sN, dom, sCap⟩ with
        | outOfFuel => rw [hAcc] at hDirect; cases hDirect
        | yield acc =>
          rw [hAcc] at hDirect
          cases hAccVal : acc.down
          · simp only [hAccVal, Bool.false_eq_true, ↓reduceIte] at hDirect
            cases hDirect
          · simp only [hAccVal, ↓reduceIte] at hDirect
            cases Option.some.inj (Rec.Outcome.yield.inj hDirect)
            have hDomSub := hAccept ⟨sN, dom, sCap⟩ (exactCapturesValue selfExact) (by cases acc; cases hAccVal; exact hAcc)
            have outEx : exactCaptures ⟨sN + 1, out.apply .only, sCap⟩ := selfExact
            refine ⟨?_, exactCapturesInstantiate outEx fresh⟩
            rw [strippedFn]
            refine .sub_all (bindingKeys targetCtx) hDomSub (λ fresh' avail _ _ => ?_)
            have hInst := (stripInstantiate (fresh' := fresh') (inputTyp := inputTyp)
              ok (out.apply .only) sCap (uncapturedOkValue selfBelow) true).1
            have hOpen := (bodyFnOpenEq (fresh := fresh) (fresh' := fresh') ok inputTyp
              (CompilerTyp.instantiate ⟨sN + 1, out.apply .only, sCap⟩ (CompilerTyp.memberAlias fresh))).2
            exact .sub_trans hInst hOpen
      | TOnlySelection value =>
        dsimp only at hDirect
        obtain ⟨⟨selL, selU⟩, _, uEx, hUncap, hUp, _, hUse⟩ := withSelectionSound ihMemK ok selfExact (allKeysInCtxEmpty context)
          (λ _ eq _ _ _ => by cases eq) (by intro h; cases h) hDirect
        dsimp only at hUse
        obtain ⟨hSub, hEx⟩ := ihApp ihMemK uEx (hUncap _ selfBelow ctxBelow).2 hUse
        exact ⟨.sub_trans hUp hSub, hEx⟩
      | TAnd left right =>
        dsimp only at hDirect
        rcases mergeResultsFalse hDirect with hL | hR | ⟨bL, bR, hL, hR, rfl⟩
        · obtain ⟨hSub, hEx⟩ := ihApp ihMemK (exactCapturesValue selfExact) (uncapturedOkValue selfBelow) hL
          exact ⟨(by
            dsimp only [ambientScope, stripped, aliasCaptures]
            rw [stripTyp]
            exact .sub_trans .sub_and_open (.sub_and11 hSub)), hEx⟩
        · obtain ⟨hSub, hEx⟩ := ihApp ihMemK (exactCapturesValue selfExact) (uncapturedOkValue selfBelow) hR
          exact ⟨(by
            dsimp only [ambientScope, stripped, aliasCaptures]
            rw [stripTyp]
            exact .sub_trans .sub_and_open (.sub_and12 hSub)), hEx⟩
        · obtain ⟨hSubL, hExL⟩ := ihApp ihMemK (exactCapturesValue selfExact) (uncapturedOkValue selfBelow) hL
          obtain ⟨hSubR, hExR⟩ := ihApp ihMemK (exactCapturesValue selfExact) (uncapturedOkValue selfBelow) hR
          refine ⟨?_, exactCapturesMergeTypes hExL hExR⟩
          have hMeet : Sub targetCtx
              (.meet (bodyFn names target fresh inputTyp bL).asType (bodyFn names target fresh inputTyp bR).asType)
              (bodyFn names target fresh inputTyp (CompilerTyp.mergeTypes false bL bR)).asType := by
            refine .sub_fn_meet (bindingKeys targetCtx) (strippedRefl ok true inputTyp) (strippedRefl ok true inputTyp)
              (λ fresh' _ _ _ _ => ?_)
            have hLOpen := (bodyFnOpenEq (fresh := fresh) (fresh' := fresh') ok inputTyp bL).1
            have hROpen := (bodyFnOpenEq (fresh := fresh) (fresh' := fresh') ok inputTyp bR).1
            have hClose : Sub (targetCtx.set fresh' (stripped (ambientScope names target) true inputTyp))
                (.meet (stripped (ambientScope (withSlot names fresh fresh') (max target fresh')) true bL)
                  (stripped (ambientScope (withSlot names fresh fresh') (max target fresh')) true bR))
                (stripped (ambientScope (withSlot names fresh fresh') (max target fresh')) true
                  (CompilerTyp.mergeTypes false bL bR)) := by
              rw [strippedMergeTypes]
              exact .sub_and_close
            have hTarget := (bodyFnOpenEq (fresh := fresh) (fresh' := fresh') ok inputTyp (CompilerTyp.mergeTypes false bL bR)).2
            exact .sub_trans (.sub_and2 (.sub_and11 hLOpen) (.sub_and12 hROpen)) (.sub_trans hClose hTarget)
          dsimp only [ambientScope, stripped, aliasCaptures]
          rw [stripTyp]
          exact .sub_trans .sub_and_open (.sub_trans (.sub_and2 (.sub_and11 hSubL) (.sub_and12 hSubR)) hMeet)
      | TOr left right =>
        dsimp only at hDirect
        obtain ⟨bL, bR, hL, hR, rfl⟩ := mergeResultsTrue hDirect
        obtain ⟨hSubL, hExL⟩ := ihApp ihMemK (exactCapturesValue selfExact) (uncapturedOkValue selfBelow) hL
        obtain ⟨hSubR, hExR⟩ := ihApp ihMemK (exactCapturesValue selfExact) (uncapturedOkValue selfBelow) hR
        refine ⟨?_, exactCapturesMergeTypes hExL hExR⟩
        have hReflExt : ∀ (fresh' : Nat) (x : CompilerTyp),
            Sub (targetCtx.set fresh' (stripped (ambientScope names target) true inputTyp))
              (stripped (ambientScope (withSlot names fresh fresh') (max target fresh')) true x)
              (stripped (ambientScope (withSlot names fresh fresh') (max target fresh')) true x) := by
          intro fresh' x
          have hAll := uncapturedOkTrue x
          unfold uncapturedOk at hAll
          rcases x with ⟨xN, xVal, xCap⟩
          exact stripSub xVal xCap
            ⟨λ _ => .absent, λ key _ => by
              by_cases same : key = fresh
              · subst key
                dsimp only [ambientScope]
                simp only [withSlot, ↓reduceIte]
                exact .present (Nat.le_max_right _ _) (Nat.le_max_right _ _) rfl
                  ⟨stripped (ambientScope names target) true inputTyp, by simp [ambientScope, NatBindings.get]⟩
              · dsimp only [ambientScope]
                simp only [withSlot, ite_eq_right same]
                cases hN : names key with
                | none => exact .absent
                | some slot =>
                  obtain ⟨entry, hC⟩ := ok.onlyBound key slot hN
                  obtain ⟨slot', sem, hN', hFits, hSem, _⟩ := ok.named key entry hC
                  cases Option.some.inj (hN.symm.trans hN')
                  exact .present (Nat.le_trans hFits (Nat.le_max_left _ _))
                    (Nat.le_trans hFits (Nat.le_max_left _ _)) rfl
                    (keyStillPresent ⟨sem, hSem⟩ fresh' (stripped (ambientScope names target) true inputTyp)),
              λ key inS _ => hAll.1 key inS, hAll.2⟩ true false
        have hLift : ∀ (branch : CompilerTyp)
            (_hInj : ∀ (fresh' : Nat),
              Sub (targetCtx.set fresh' (stripped (ambientScope names target) true inputTyp))
                (stripped (ambientScope (withSlot names fresh fresh') (max target fresh')) true branch)
                (.join (stripped (ambientScope (withSlot names fresh fresh') (max target fresh')) true bL)
                  (stripped (ambientScope (withSlot names fresh fresh') (max target fresh')) true bR))),
            Sub targetCtx (bodyFn names target fresh inputTyp branch).asType
              (bodyFn names target fresh inputTyp (CompilerTyp.mergeTypes true bL bR)).asType := by
          intro branch hInj
          refine .sub_all (bindingKeys targetCtx) (strippedRefl ok true inputTyp) (λ fresh' _ _ _ => ?_)
          have hOpen := (bodyFnOpenEq (fresh := fresh) (fresh' := fresh') ok inputTyp branch).1
          have hTarget := (bodyFnOpenEq (fresh := fresh) (fresh' := fresh') ok inputTyp (CompilerTyp.mergeTypes true bL bR)).2
          have hClose : Sub (targetCtx.set fresh' (stripped (ambientScope names target) true inputTyp))
              (stripped (ambientScope (withSlot names fresh fresh') (max target fresh')) true branch)
              (stripped (ambientScope (withSlot names fresh fresh') (max target fresh')) true
                (CompilerTyp.mergeTypes true bL bR)) := by
            rw [strippedMergeTypes]
            exact .sub_trans (hInj fresh') .sub_or_close
          exact .sub_trans hOpen (.sub_trans hClose hTarget)
        have hLiftL := hLift bL (λ fresh' => .sub_or21 (hReflExt fresh' bL))
        have hLiftR := hLift bR (λ fresh' => .sub_or22 (hReflExt fresh' bR))
        dsimp only [ambientScope, stripped, aliasCaptures]
        rw [stripTyp]
        exact .sub_trans .sub_or_open (.sub_or1 (.sub_trans hSubL hLiftL) (.sub_trans hSubR hLiftR))
      | TTop => cases hDirect
      | TLit => cases hDirect
      | TOnlyMember _ _ => cases hDirect
    · unfold CompilerTyp.viaBounds at h2; cases h2
    · unfold CompilerTyp.viaBounds at h2; cases h2

end

/-- Main mutual soundness proof for `memberBounds` and `subtypeWith` by strong induction on fuel. -/
private theorem subtypeWithSound (fuel : Nat) : subtypeSoundAt fuel := by
  induction fuel using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      refine ⟨?_, ?_⟩
      · intro _ _ _ _ _ _ _ _ _ _ found
        unfold CompilerTyp.memberBounds CompilerTyp.project at found
        cases found
      · intro _ _ _ _ _ _ _ _ _ _ _ _ _ accepted
        unfold CompilerTyp.subtypeWith at accepted
        cases accepted
    | succ k =>
      have ihLe : ∀ (j : Nat) (_le : j ≤ k), subtypeSoundAt j := λ j le => ih j (Nat.lt_succ_of_le le)
      have ihLt : ∀ (j : Nat) (_lt : j < k), memberBoundsSoundAt j :=
        λ j lt => (ih j (Nat.lt_trans lt (Nat.lt_succ_self k))).memberBounds
      refine ⟨?_, ?_⟩
      · intro context targetCtx names target self bounds interval ok selfExact boundsInCtx found
        unfold CompilerTyp.memberBounds CompilerTyp.project at found
        dsimp only [Rec.Outcome.flatMap] at found
        let inv (iv : CompilerTyp.MemberInterval) : Prop :=
          Sub targetCtx (stripped (ambientScope names target) true self) (memberSem names target iv) ∧
            exactCaptures iv.1 ∧ exactCaptures iv.2 ∧
            ∀ (allowed : KeyPred) (_selfOk : uncapturedOk allowed self) (_ctxOk : contextUncapturedOk allowed context),
              uncapturedOk allowed iv.1 ∧ uncapturedOk allowed iv.2
        have hMbDef : ∀ (s : CompilerTyp) (b : NatBindings CompilerTyp),
            CompilerTyp.project s context b (λ typ => .yield (CompilerTyp.declaredMember typ)) memberMerge true k =
              CompilerTyp.memberBounds s context b k := by
          intro s b; unfold CompilerTyp.memberBounds; rfl
        have hDirect : ∀ (iv : CompilerTyp.MemberInterval),
            (match self.value with
              | .TOnlySelection value =>
                CompilerTyp.withSelection value self.captured context bounds none
                  (λ (_, upper) => CompilerTyp.project upper context bounds
                    (λ typ => .yield (CompilerTyp.declaredMember typ)) memberMerge true k) k
              | .TAnd left right =>
                mergeResults false (memberMerge false)
                  (CompilerTyp.project { self with value := left } context bounds
                    (λ typ => .yield (CompilerTyp.declaredMember typ)) memberMerge true k)
                  (λ _ => CompilerTyp.project { self with value := right } context bounds
                    (λ typ => .yield (CompilerTyp.declaredMember typ)) memberMerge true k)
              | .TOr left right =>
                mergeResults true (memberMerge true)
                  (CompilerTyp.project { self with value := left } context bounds
                    (λ typ => .yield (CompilerTyp.declaredMember typ)) memberMerge true k)
                  (λ _ => CompilerTyp.project { self with value := right } context bounds
                    (λ typ => .yield (CompilerTyp.declaredMember typ)) memberMerge true k)
              | _ => .yield (CompilerTyp.declaredMember self)) = .yield (some iv) → inv iv := by
          intro iv hDir
          rcases self with ⟨sN, sVal, sCap⟩
          cases sVal with
          | TOnlySelection value =>
            obtain ⟨⟨selL, selU⟩, _, uEx, hUncapSel, hUp, _, hUse⟩ := withSelectionSound ihLt ok selfExact boundsInCtx
              (λ _ eq _ _ _ => by cases eq) (by intro h; cases h) hDir
            dsimp only at hUse
            rw [hMbDef] at hUse
            obtain ⟨hSub, hEx1, hEx2, hUncap⟩ := (ihLe k (Nat.le_refl k)).memberBounds ok uEx boundsInCtx hUse
            exact ⟨.sub_trans hUp hSub, hEx1, hEx2, λ allowed sOk cOk => hUncap allowed (hUncapSel allowed sOk cOk).2 cOk⟩
          | TAnd left right =>
            rcases mergeResultsFalse hDir with hL | hR | ⟨a, b, hL, hR, rfl⟩
            · rw [hMbDef] at hL
              obtain ⟨hSub, hEx1, hEx2, hUncap⟩ := (ihLe k (Nat.le_refl k)).memberBounds ok (exactCapturesValue selfExact) boundsInCtx hL
              exact ⟨(by dsimp only [ambientScope, stripped, aliasCaptures]; rw [stripTyp]; exact .sub_trans .sub_and_open (.sub_and11 hSub)),
                hEx1, hEx2, λ allowed sOk cOk => hUncap allowed (uncapturedOkValue sOk) cOk⟩
            · rw [hMbDef] at hR
              obtain ⟨hSub, hEx1, hEx2, hUncap⟩ := (ihLe k (Nat.le_refl k)).memberBounds ok (exactCapturesValue selfExact) boundsInCtx hR
              exact ⟨(by dsimp only [ambientScope, stripped, aliasCaptures]; rw [stripTyp]; exact .sub_trans .sub_and_open (.sub_and12 hSub)),
                hEx1, hEx2, λ allowed sOk cOk => hUncap allowed (uncapturedOkValue sOk) cOk⟩
            · rw [hMbDef] at hL hR
              obtain ⟨hSubA, hA1, hA2, hUA⟩ := (ihLe k (Nat.le_refl k)).memberBounds ok (exactCapturesValue selfExact) boundsInCtx hL
              obtain ⟨hSubB, hB1, hB2, hUB⟩ := (ihLe k (Nat.le_refl k)).memberBounds ok (exactCapturesValue selfExact) boundsInCtx hR
              obtain ⟨⟨hEx1, hEx2⟩, hUM⟩ := memberMergeProps (union := false) ⟨hA1, hA2⟩ ⟨hB1, hB2⟩
              refine ⟨?_, hEx1, hEx2, λ allowed sOk cOk =>
                hUM allowed (hUA allowed (uncapturedOkValue sOk) cOk) (hUB allowed (uncapturedOkValue sOk) cOk)⟩
              have hMeet := memberMergeFalseSub hSubA hSubB
              dsimp only [ambientScope, stripped, aliasCaptures]
              rw [stripTyp]
              exact .sub_trans .sub_and_open hMeet
          | TOr left right =>
            obtain ⟨a, b, hL, hR, rfl⟩ := mergeResultsTrue hDir
            rw [hMbDef] at hL hR
            obtain ⟨hSubA, hA1, hA2, hUA⟩ := (ihLe k (Nat.le_refl k)).memberBounds ok (exactCapturesValue selfExact) boundsInCtx hL
            obtain ⟨hSubB, hB1, hB2, hUB⟩ := (ihLe k (Nat.le_refl k)).memberBounds ok (exactCapturesValue selfExact) boundsInCtx hR
            obtain ⟨⟨hEx1, hEx2⟩, hUM⟩ := memberMergeProps (union := true) ⟨hA1, hA2⟩ ⟨hB1, hB2⟩
            refine ⟨?_, hEx1, hEx2, λ allowed sOk cOk =>
              hUM allowed (hUA allowed (uncapturedOkValue sOk) cOk) (hUB allowed (uncapturedOkValue sOk) cOk)⟩
            have hJoin := memberMergeTrueSub ok hSubA hSubB
            dsimp only [ambientScope, stripped, aliasCaptures]
            rw [stripTyp]
            exact .sub_trans .sub_or_open hJoin
          | TOnlyMember lower upper =>
            cases Option.some.inj (Rec.Outcome.yield.inj hDir)
            refine ⟨?_, exactCapturesValue selfExact, exactCapturesValue selfExact,
              λ allowed sOk _ => ⟨uncapturedOkValue sOk, uncapturedOkValue sOk⟩⟩
            simpa only [ambientScope, stripped, stripTyp, aliasCaptures, memberSem, Bool.not_true] using
              strippedRefl ok true ⟨sN, .TOnlyMember lower upper, sCap⟩
          | TBot =>
            cases Option.some.inj (Rec.Outcome.yield.inj hDir)
            refine ⟨?_, exactCapturesValue selfExact, selfExact, λ allowed sOk _ => ⟨uncapturedOkValue sOk, sOk⟩⟩
            dsimp only [ambientScope, stripped, aliasCaptures]
            rw [stripTyp]
            exact .sub_bot _
          | TTop => cases hDir
          | TLit => cases hDir
          | TFn _ _ => cases hDir
        split at found
        · case h_1 mayInherit _ =>
          cases hMay : mayInherit.down
          · simp only [hMay, Bool.not_false, ↓reduceIte] at found
            exact hDirect interval found
          · simp only [hMay, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at found
            have hViaOk : ∀ (res : Rec.Outcome (Option CompilerTyp.MemberInterval))
                (res2 : (_unit : Unit) → Rec.Outcome (Option CompilerTyp.MemberInterval)),
                (∀ iv, res = .yield (some iv) → inv iv) →
                (∀ iv, res2 () = .yield (some iv) → inv iv) →
                ∀ iv, mergeResults false (memberMerge false) res res2 = .yield (some iv) → inv iv := by
              intro r1 r2 hr1 hr2 iv hM
              rcases mergeResultsFalse hM with h1 | h2 | ⟨a, b, h1, h2, rfl⟩
              · exact hr1 iv h1
              · exact hr2 iv h2
              · obtain ⟨hSubA, hA1, hA2, hUA⟩ := hr1 a h1
                obtain ⟨hSubB, hB1, hB2, hUB⟩ := hr2 b h2
                obtain ⟨⟨hEx1, hEx2⟩, hUM⟩ := memberMergeProps (union := false) ⟨hA1, hA2⟩ ⟨hB1, hB2⟩
                exact ⟨.sub_trans (.sub_and2 (strippedRefl ok true self) (strippedRefl ok true self))
                    (memberMergeFalseSub hSubA hSubB),
                  hEx1, hEx2, λ allowed sOk cOk => hUM allowed (hUA allowed sOk cOk) (hUB allowed sOk cOk)⟩
            have hVia : ∀ iv,
                CompilerTyp.viaBounds context bounds none (mergeResults false (memberMerge false))
                  (λ lower upper remaining =>
                    andThen (CompilerTyp.project upper context remaining
                      (λ typ => .yield (CompilerTyp.declaredMember typ)) memberMerge true k) (λ value =>
                      (CompilerTyp.subtypeWith self lower context remaining remaining k).map
                        (λ acc => if acc.down then some value else none))) k false bounds = .yield (some iv) →
                inv iv :=
              viaBoundsSound (P := λ r => ∀ iv, r = .yield (some iv) → inv iv) ihLe ok boundsInCtx
                (λ _ h => by cases h) (λ _ h => by cases h) hViaOk
                (λ lower upper remaining lEx uEx remInCtx hLUUncap hLU iv hUse => by
                  obtain ⟨val, hMb, hMap⟩ := withResultSome hUse (by intro h; cases h)
                  dsimp only [Rec.Outcome.map] at hMap
                  cases hSub : CompilerTyp.subtypeWith self lower context remaining remaining k with
                  | outOfFuel => rw [hSub] at hMap; cases hMap
                  | yield acc =>
                    rw [hSub] at hMap
                    cases hAccVal : acc.down
                    · simp only [hAccVal, Bool.false_eq_true, ↓reduceIte] at hMap; cases hMap
                    · simp only [hAccVal, ↓reduceIte] at hMap
                      cases Option.some.inj (Rec.Outcome.yield.inj hMap)
                      rw [hMbDef] at hMb
                      obtain ⟨hSubUp, hEx1, hEx2, hUncapUp⟩ := (ihLe k (Nat.le_refl k)).memberBounds ok uEx remInCtx hMb
                      have hSubSelf := (ihLe k (Nat.le_refl k)).subtypeWith ok selfExact lEx remInCtx remInCtx
                        (by cases acc; cases hAccVal; exact hSub)
                      exact ⟨.sub_trans hSubSelf (.sub_trans hLU hSubUp), hEx1, hEx2,
                        λ allowed _ cOk => hUncapUp allowed (hLUUncap allowed cOk).2 cOk⟩)
                boundsInCtx
            exact hViaOk _ _ hDirect hVia interval found
        · cases found
      · intro context targetCtx names target left right scope bounds ok leftExact rightExact scopeInCtx boundsInCtx accepted
        unfold CompilerTyp.subtypeWith at accepted
        rcases combineTrue accepted with hDirect | hVia
        · have hViaSides :
              (let viaSide (typ : CompilerTyp) (source : Bool) (check : (part : CompilerTyp) → Rec.Outcome CompilerTyp.Subtyping) :=
                match typ.value, source with
                | .TAnd l r, true
                | .TOr l r, false =>
                  CompilerTyp.combine ⟨true⟩ (check { typ with value := l }) (λ _ =>
                    CompilerTyp.combine ⟨true⟩ (check { typ with value := r }) (λ _ =>
                      CompilerTyp.splitLattice typ context bounds source
                        (λ a b => CompilerTyp.combine ⟨false⟩ (check a) (λ _ => check b)) k))
                | .TOnlySelection value, _ =>
                  CompilerTyp.withSelection value typ.captured context bounds ⟨false⟩
                    (λ (lower, bound) => check (if source then bound else lower)) k
                    (some (CompilerTyp.combine ⟨true⟩))
                | _, _ => .yield ⟨false⟩
              CompilerTyp.combine ⟨true⟩
                (viaSide left true (λ typ => CompilerTyp.subtypeWith typ right context scope bounds k))
                (λ _ => viaSide right false (λ typ => CompilerTyp.subtypeWith left typ context scope bounds k))) = .yield ⟨true⟩ →
              Sub targetCtx (stripped (ambientScope names target) true left)
                (stripped (ambientScope names target) false right) := by
            intro hSides
            rcases combineTrue hSides with hLeftSide | hRightSide
            · rcases left with ⟨lN, lVal, lCap⟩
              cases lVal with
              | TAnd l r =>
                dsimp only at hLeftSide
                rcases combineTrue hLeftSide with h1 | hRest
                · have hSub := (ihLe k (Nat.le_refl k)).subtypeWith ok (exactCapturesValue leftExact) rightExact scopeInCtx boundsInCtx h1
                  dsimp only [ambientScope, stripped, aliasCaptures]
                  rw [stripTyp]
                  exact .sub_trans .sub_and_open (.sub_and11 hSub)
                · rcases combineTrue hRest with h2 | hSplit
                  · have hSub := (ihLe k (Nat.le_refl k)).subtypeWith ok (exactCapturesValue leftExact) rightExact scopeInCtx boundsInCtx h2
                    dsimp only [ambientScope, stripped, aliasCaptures]
                    rw [stripTyp]
                    exact .sub_trans .sub_and_open (.sub_and12 hSub)
                  · have hSplitSub := splitLatticeSound ihLt ok boundsInCtx leftExact hSplit
                      (.closure .empty ⟨0, .TTop, .empty⟩) (stripped (ambientScope names target) false right)
                      (.sub_top _) (λ a b aEx bEx hit => by
                        obtain ⟨hA, hB⟩ := combineFalse hit
                        exact .sub_and12 (.sub_or1
                          ((ihLe k (Nat.le_refl k)).subtypeWith ok aEx rightExact scopeInCtx boundsInCtx hA)
                          ((ihLe k (Nat.le_refl k)).subtypeWith ok bEx rightExact scopeInCtx boundsInCtx hB)))
                    exact .sub_trans (.sub_and2 (.sub_top _) (strippedRefl ok true ⟨lN, .TAnd l r, lCap⟩)) hSplitSub
              | TOnlySelection value =>
                dsimp only at hLeftSide
                obtain ⟨⟨selL, selU⟩, _, uEx, _, hUp, _, hUse⟩ := withSelectionSound ihLt ok leftExact boundsInCtx
                  (λ _ eq _ _ hit => by cases Option.some.inj eq; exact combineTrue hit)
                  (by intro h; cases h) hLeftSide
                simp only [ite_true] at hUse
                exact .sub_trans hUp ((ihLe k (Nat.le_refl k)).subtypeWith ok uEx rightExact scopeInCtx boundsInCtx hUse)
              | TTop => cases hLeftSide
              | TBot => cases hLeftSide
              | TLit => cases hLeftSide
              | TOr _ _ => cases hLeftSide
              | TOnlyMember _ _ => cases hLeftSide
              | TFn _ _ => cases hLeftSide
            · rcases right with ⟨rN, rVal, rCap⟩
              cases rVal with
              | TOr l r =>
                dsimp only at hRightSide
                rcases combineTrue hRightSide with h1 | hRest
                · have hSub := (ihLe k (Nat.le_refl k)).subtypeWith ok leftExact (exactCapturesValue rightExact) scopeInCtx boundsInCtx h1
                  dsimp only [ambientScope, stripped, aliasCaptures]
                  rw [stripTyp]
                  exact .sub_trans (.sub_or21 hSub) .sub_or_close
                · rcases combineTrue hRest with h2 | hSplit
                  · have hSub := (ihLe k (Nat.le_refl k)).subtypeWith ok leftExact (exactCapturesValue rightExact) scopeInCtx boundsInCtx h2
                    dsimp only [ambientScope, stripped, aliasCaptures]
                    rw [stripTyp]
                    exact .sub_trans (.sub_or22 hSub) .sub_or_close
                  · have hSplitSub := splitLatticeSound ihLt ok boundsInCtx rightExact hSplit
                      (stripped (ambientScope names target) true left) (.closure .empty ⟨0, .TBot, .empty⟩)
                      (.sub_bot _) (λ a b aEx bEx hit => by
                        obtain ⟨hA, hB⟩ := combineFalse hit
                        exact .sub_or22 (.sub_and2
                          ((ihLe k (Nat.le_refl k)).subtypeWith ok leftExact aEx scopeInCtx boundsInCtx hA)
                          ((ihLe k (Nat.le_refl k)).subtypeWith ok leftExact bEx scopeInCtx boundsInCtx hB)))
                    exact .sub_trans hSplitSub (.sub_or1 (.sub_bot _) (strippedRefl ok false ⟨rN, .TOr l r, rCap⟩))
              | TOnlySelection value =>
                dsimp only at hRightSide
                obtain ⟨⟨selL, selU⟩, lEx, _, _, _, hDn, hUse⟩ := withSelectionSound ihLt ok rightExact boundsInCtx
                  (λ _ eq _ _ hit => by cases Option.some.inj eq; exact combineTrue hit)
                  (by intro h; cases h) hRightSide
                simp only [Bool.false_eq_true, ite_false] at hUse
                exact .sub_trans ((ihLe k (Nat.le_refl k)).subtypeWith ok leftExact lEx scopeInCtx boundsInCtx hUse) hDn
              | TTop => cases hRightSide
              | TBot => cases hRightSide
              | TLit => cases hRightSide
              | TAnd _ _ => cases hRightSide
              | TOnlyMember _ _ => cases hRightSide
              | TFn _ _ => cases hRightSide
          have hCompareMember : ∀ {rN : Nat} {rCap : NatBindings CompilerTyp} (lower bound : Typ rN)
              (_rEx : exactCaptures ⟨rN, .TOnlyMember lower bound, rCap⟩),
              withResult (CompilerTyp.memberBounds left context .empty k) ⟨false⟩ (λ (sourceLower, sourceUpper) =>
                CompilerTyp.combine ⟨false⟩ (CompilerTyp.subtypeWith ⟨rN, lower, rCap⟩ sourceLower context scope scope k)
                  (λ _ => CompilerTyp.subtypeWith sourceUpper ⟨rN, bound, rCap⟩ context scope scope k)) = .yield ⟨true⟩ →
              Sub targetCtx (stripped (ambientScope names target) true left)
                (stripped (ambientScope names target) false ⟨rN, .TOnlyMember lower bound, rCap⟩) := by
            intro rN rCap lower bound rEx hCm
            obtain ⟨⟨srcL, srcU⟩, hMb, hComb⟩ := withResultSome hCm (by intro h; cases h)
            obtain ⟨hLo, hHi⟩ := combineFalse hComb
            obtain ⟨hSubLeft, srcLEx, srcUEx, _⟩ := (ihLe k (Nat.le_refl k)).memberBounds ok leftExact (allKeysInCtxEmpty context) hMb
            have hLoSub := (ihLe k (Nat.le_refl k)).subtypeWith ok (exactCapturesValue rEx) srcLEx scopeInCtx scopeInCtx hLo
            have hHiSub := (ihLe k (Nat.le_refl k)).subtypeWith ok srcUEx (exactCapturesValue rEx) scopeInCtx scopeInCtx hHi
            have hMem : Sub targetCtx (memberSem names target (srcL, srcU))
                (stripped (ambientScope names target) false ⟨rN, .TOnlyMember lower bound, rCap⟩) := by
              dsimp only [ambientScope, stripped, aliasCaptures, memberSem]
              rw [stripTyp]
              exact .sub_mem
                (left := ⟨.empty, ⟨target, stripTyp false names target (λ _ => none) srcL, .empty⟩,
                  stripTyp true names target (λ _ => none) srcU⟩)
                (right := ⟨.empty, ⟨target, stripTyp true names target (λ _ => none) ⟨rN, lower, rCap⟩, .empty⟩,
                  stripTyp false names target (λ _ => none) ⟨rN, bound, rCap⟩⟩) hLoSub hHiSub
            exact .sub_trans hSubLeft hMem
          have hCompareFunction : ∀ {rN : Nat} {rCap : NatBindings CompilerTyp} (input : Typ rN) (output : Binder rN .typ)
              (_rEx : exactCaptures ⟨rN, .TFn input output, rCap⟩),
              (let inputTyp : CompilerTyp := ⟨rN, input, rCap⟩
               let fresh := CompilerTyp.freshIndex left.n left.captured context (CompilerTyp.scopeIndex ⟨rN, .TFn input output, rCap⟩)
               let alias := CompilerTyp.memberAlias fresh
               let targetOut : CompilerTyp := ⟨rN + 1, output.apply .only, rCap⟩
               withResult (CompilerTyp.applyFnType left context .empty
                 (λ domain body => (CompilerTyp.subtypeWith inputTyp domain context scope scope k).map
                   (λ acc => if acc.down then some (CompilerTyp.instantiate body alias) else none))
                 CompilerTyp.mergeTypes ⟨0, .TBot, .empty⟩ k) ⟨false⟩ (λ body =>
                   let scope' := scope.set fresh inputTyp
                   CompilerTyp.subtypeWith body (CompilerTyp.instantiate targetOut alias) (context.set fresh inputTyp) scope' scope' k)) = .yield ⟨true⟩ →
              Sub targetCtx (stripped (ambientScope names target) true left)
                (stripped (ambientScope names target) false ⟨rN, .TFn input output, rCap⟩) := by
            intro rN rCap input output rEx hCf
            let inputTyp : CompilerTyp := ⟨rN, input, rCap⟩
            let fresh := CompilerTyp.freshIndex left.n left.captured context (CompilerTyp.scopeIndex ⟨rN, .TFn input output, rCap⟩)
            let alias := CompilerTyp.memberAlias fresh
            let targetOut : CompilerTyp := ⟨rN + 1, output.apply .only, rCap⟩
            have hFreshLeft : CompilerTyp.scopeIndex left < fresh := by
              rcases left with ⟨lN, lV, lCap⟩
              dsimp only [fresh, CompilerTyp.freshIndex]
              rw [CompilerTyp.scopeIndex]
              omega
            have hFreshCtx : CompilerTyp.bindingIndex context < fresh := by
              dsimp only [fresh, CompilerTyp.freshIndex]; omega
            have hFreshRight : CompilerTyp.scopeIndex ⟨rN, .TFn input output, rCap⟩ < fresh := by
              dsimp only [fresh, CompilerTyp.freshIndex]; omega
            have hCtxBelow : contextUncapturedOk (λ key => key < fresh) context :=
              λ _ _ f => uncapturedOkBelow (Nat.lt_of_le_of_lt (lookupLimits f).2.1 hFreshCtx)
            obtain ⟨body, hApp, hBodySub⟩ := withResultSome hCf (by intro h; cases h)
            obtain ⟨hSelfFn, bodyEx⟩ := applyFnTypeSound ihLt ok hCtxBelow
              (λ domain dEx hit => (ihLe k (Nat.le_refl k)).subtypeWith ok (exactCapturesValue rEx) dEx scopeInCtx scopeInCtx hit)
              leftExact (uncapturedOkBelow hFreshLeft) hApp
            have hFnRight : Sub targetCtx (bodyFn names target fresh inputTyp body).asType
                (stripped (ambientScope names target) false ⟨rN, .TFn input output, rCap⟩) := by
              rw [strippedFn]
              refine .sub_all (bindingKeys targetCtx) (strippedRefl ok true inputTyp) (λ fresh' avail _ _ => ?_)
              have hAbsent : targetCtx fresh' = none := bindingKeysNone avail
              have hInBelow : uncapturedOk (λ index => index < fresh) inputTyp :=
                uncapturedOkValue (self := ⟨rN, .TFn input output, rCap⟩) (uncapturedOkBelow hFreshRight)
              have hInEx : exactCaptures inputTyp :=
                exactCapturesValue (self := ⟨rN, .TFn input output, rCap⟩) rEx
              have ok' := ctxOkExtend ok hFreshCtx hInBelow hInEx hAbsent
              have scopeInCtx' := allKeysInCtxSet scopeInCtx fresh inputTyp
              have targetOutEx : exactCaptures targetOut := rEx
              have hBodySem := (ihLe k (Nat.le_refl k)).subtypeWith ok' bodyEx
                (exactCapturesInstantiate targetOutEx fresh) scopeInCtx' scopeInCtx' hBodySub
              have hOpenL := (bodyFnOpenEq (fresh := fresh) (fresh' := fresh') ok inputTyp body).1
              have hTopBelow : uncapturedOk (λ index => index < fresh) ⟨rN, .TTop, rCap⟩ :=
                uncapturedOkValue (self := ⟨rN, .TFn input output, rCap⟩) (uncapturedOkBelow hFreshRight)
              have hOpenR := (stripInstantiate (fresh := fresh) (fresh' := fresh') (inputTyp := inputTyp)
                ok (output.apply .only) rCap hTopBelow false).2
              exact .sub_trans hOpenL (.sub_trans hBodySem hOpenR)
            exact .sub_trans hSelfFn hFnRight
          have hRightAnd : ∀ {rN : Nat} {rCap : NatBindings CompilerTyp} (rL rR : Typ rN)
              (_rEx : exactCaptures ⟨rN, .TAnd rL rR, rCap⟩),
              CompilerTyp.combine ⟨false⟩ (CompilerTyp.subtypeWith left ⟨rN, rL, rCap⟩ context scope bounds k)
                (λ _ => CompilerTyp.subtypeWith left ⟨rN, rR, rCap⟩ context scope bounds k) = .yield ⟨true⟩ →
              Sub targetCtx (stripped (ambientScope names target) true left)
                (stripped (ambientScope names target) false ⟨rN, .TAnd rL rR, rCap⟩) := by
            intro rN rCap rL rR rEx hC
            obtain ⟨h1, h2⟩ := combineFalse hC
            dsimp only [ambientScope, stripped, aliasCaptures]
            conv => rhs; rw [stripTyp]
            exact .sub_trans (.sub_and2
              ((ihLe k (Nat.le_refl k)).subtypeWith ok leftExact (exactCapturesValue rEx) scopeInCtx boundsInCtx h1)
              ((ihLe k (Nat.le_refl k)).subtypeWith ok leftExact (exactCapturesValue rEx) scopeInCtx boundsInCtx h2))
              .sub_and_close
          have hRightTop : ∀ {rN : Nat} {rCap : NatBindings CompilerTyp},
              Sub targetCtx (stripped (ambientScope names target) true left)
                (stripped (ambientScope names target) false ⟨rN, .TTop, rCap⟩) := by
            intro rN rCap
            dsimp only [ambientScope, stripped, aliasCaptures]
            conv => rhs; rw [stripTyp]
            exact .sub_top _
          rcases left with ⟨lN, lVal, lCap⟩
          rcases right with ⟨rN, rVal, rCap⟩
          cases lVal with
          | TBot =>
            dsimp only [ambientScope, stripped, aliasCaptures]; rw [stripTyp]; exact .sub_bot _
          | TOr lL lR =>
            cases rVal with
            | TTop => exact hRightTop
            | _ =>
              dsimp only at hDirect
              obtain ⟨h1, h2⟩ := combineFalse hDirect
              dsimp only [ambientScope, stripped, aliasCaptures]; conv => lhs; rw [stripTyp]
              exact .sub_trans .sub_or_open (.sub_or1
                ((ihLe k (Nat.le_refl k)).subtypeWith ok (exactCapturesValue leftExact) rightExact scopeInCtx boundsInCtx h1)
                ((ihLe k (Nat.le_refl k)).subtypeWith ok (exactCapturesValue leftExact) rightExact scopeInCtx boundsInCtx h2))
          | TTop =>
            cases rVal with
            | TTop => exact hRightTop
            | TAnd rL rR => exact hRightAnd rL rR rightExact hDirect
            | _ => dsimp only at hViaSides hDirect; exact hViaSides hDirect
          | TLit =>
            cases rVal with
            | TTop => exact hRightTop
            | TLit =>
              dsimp only [ambientScope, stripped, aliasCaptures]; rw [stripTyp, stripTyp]; exact .sub_lit
            | TAnd rL rR => exact hRightAnd rL rR rightExact hDirect
            | _ => dsimp only at hViaSides hDirect; exact hViaSides hDirect
          | TOnlyMember lLo lHi =>
            cases rVal with
            | TTop => exact hRightTop
            | TAnd rL rR => exact hRightAnd rL rR rightExact hDirect
            | TOnlyMember rLo rHi => exact hCompareMember rLo rHi rightExact hDirect
            | _ => dsimp only at hViaSides hDirect; exact hViaSides hDirect
          | TFn lIn lOut =>
            cases rVal with
            | TTop => exact hRightTop
            | TAnd rL rR => exact hRightAnd rL rR rightExact hDirect
            | TFn rIn rOut => exact hCompareFunction rIn rOut rightExact hDirect
            | _ => dsimp only at hViaSides hDirect; exact hViaSides hDirect
          | TAnd lL lR =>
            cases rVal with
            | TTop => exact hRightTop
            | TAnd rL rR => exact hRightAnd rL rR rightExact hDirect
            | TOnlyMember rLo rHi =>
              dsimp only at hViaSides hDirect
              rcases combineTrue hDirect with hCm | hVs
              · exact hCompareMember rLo rHi rightExact hCm
              · exact hViaSides hVs
            | TFn rIn rOut =>
              dsimp only at hViaSides hDirect
              rcases combineTrue hDirect with hCf | hVs
              · exact hCompareFunction rIn rOut rightExact hCf
              · exact hViaSides hVs
            | _ => dsimp only at hViaSides hDirect; exact hViaSides hDirect
          | TOnlySelection lPure =>
            cases rVal with
            | TTop => exact hRightTop
            | TAnd rL rR => exact hRightAnd rL rR rightExact hDirect
            | TOnlySelection rPure =>
              cases lPure with
              | val _ =>
                cases rPure <;> (dsimp only at hViaSides hDirect; exact hViaSides hDirect)
              | ref lCar lUnder =>
                cases rPure with
                | val _ => dsimp only at hViaSides hDirect; exact hViaSides hDirect
                | ref rCar rUnder =>
                  dsimp only at hViaSides hDirect
                  split at hDirect
                  · rename_i hCond
                    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Option.isSome_iff_exists] at hCond
                    obtain ⟨⟨⟨hIdx, hLCap⟩, hRCap⟩, ⟨entry, hCtx⟩⟩ := hCond
                    obtain ⟨slot, sem, hN, hFits, hSem, _⟩ := ok.named _ entry hCtx
                    obtain ⟨refUnder, refFound, refSlot⟩ := referenceFound hFits
                    dsimp only [ambientScope, stripped, aliasCaptures]
                    rw [stripTyp, stripTyp]
                    dsimp only
                    rw [hLCap, ← hIdx, hRCap, hN, stripRefFound refFound, stripRefFound refFound]
                    exact .sub_refl_sel refSlot refSlot rfl rfl (.hypothetical rfl rfl hSem)
                  · exact hViaSides hDirect
            | _ => dsimp only at hViaSides hDirect; exact hViaSides hDirect
        · exact viaBoundsSound (P := λ r => r = .yield (⟨true⟩ : CompilerTyp.Subtyping) →
              Sub targetCtx (stripped (ambientScope names target) true left)
                (stripped (ambientScope names target) false right))
            ihLe ok boundsInCtx (λ h => by cases h) (λ h => by cases h)
            (λ a b pa pb hit => by
              rcases combineTrue hit with h1 | h2
              · exact pa h1
              · exact pb h2)
            (λ lower bound remaining lEx uEx remInCtx _ hLU hit => by
              obtain ⟨h1, h2⟩ := combineFalse hit
              have hSub1 := (ihLe k (Nat.le_refl k)).subtypeWith ok leftExact lEx scopeInCtx remInCtx h1
              have hSub2 := (ihLe k (Nat.le_refl k)).subtypeWith ok
                (exactCapturesMergeTypes leftExact uEx) rightExact scopeInCtx remInCtx h2
              have hClose : Sub targetCtx (stripped (ambientScope names target) true left)
                  (stripped (ambientScope names target) true (CompilerTyp.mergeTypes false left bound)) := by
                rw [strippedMergeTypes]
                exact .sub_trans (.sub_and2 (strippedRefl ok true left) (.sub_trans hSub1 hLU)) .sub_and_close
              exact .sub_trans hClose hSub2)
            boundsInCtx hVia

theorem subtypeSound {left right context}
    (leftExact : exactCaptures left) (rightExact : exactCaptures right)
    (contextExact : ∀ (index : Nat) (entry : CompilerTyp) (_found : context index = some entry), exactCaptures entry)
    (accepted : left.subtype right context fuel = .yield true) :
    Sub (liftContext context) (.closure .empty left) (.closure .empty right) := by
  obtain ⟨attempt, hAttempt⟩ := subtypeAttempt accepted
  let names : SlotMap := λ index => (context index).map (λ _ => index)
  let target : Nat := CompilerTyp.bindingIndex context
  let sc := ambientScope names target
  have hRaw : ∀ (captures : NatBindings CompilerTyp),
      rawAgreement (liftContext context) sc captures captures := by
    intro captures
    refine ⟨λ index slot named => ?_, (λ _ _ h => by cases h), λ _ _ => rfl⟩
    dsimp only [sc, ambientScope, names] at named
    cases hCtx : context index with
    | none => rw [hCtx] at named; cases named
    | some entry =>
      rw [hCtx] at named
      cases Option.some.inj named
      exact ⟨rfl, (lookupLimits hCtx).1, rfl, ⟨.closure .empty entry, by rw [liftContextGet, hCtx]; rfl⟩⟩
  have ok : ctxOk context (liftContext context) names target := by
    refine ⟨contextExact, λ index entry found => ?_, λ index slot named => ?_⟩
    · refine ⟨index, .closure .empty entry, by simp [names, found], (lookupLimits found).1,
        by rw [liftContextGet, found]; rfl, ?_⟩
      rcases entry with ⟨eN, eVal, eCap⟩
      exact stripApprox eVal eCap eCap (hRaw eCap) (contextExact index _ found) true
    · dsimp only [names] at named
      cases hCtx : context index with
      | none => rw [hCtx] at named; cases named
      | some entry => exact ⟨entry, rfl⟩
  have hMid := (subtypeWithSound attempt).subtypeWith ok leftExact rightExact
    (allKeysInCtxSelf context) (allKeysInCtxSelf context) hAttempt
  rcases left with ⟨lN, lVal, lCap⟩
  rcases right with ⟨rN, rVal, rCap⟩
  have hL := stripApprox lVal lCap lCap (hRaw lCap) leftExact true
  have hR := stripApprox rVal rCap rCap (hRaw rCap) rightExact false
  exact .sub_trans hL (.sub_trans hMid hR)

/-- Equate a reference under an arbitrary runtime with its semantic slot, following any installed alias. -/
private theorem referenceAliasRt {ctx runtime index slot alias captured} {source : Parameters} {carrier}
    {under : source.Under (SerialParams n)}
    (selected : under.sourceIndex.down = index)
    (found : (captured : NatBindings CompilerTyp) index = (alias : Option Nat).map CompilerTyp.memberAlias)
    (identity : alias.getD index = slot)
    (noRuntime : runtime slot = none)
    (available : ∃ entry, ctx slot = some entry) :
    let original := selection ⟨runtime, n, .ref carrier under, captured⟩
    let named := selection ⟨.empty, slot, .ref (P' := SerialParams slot) .only .same, .empty⟩
    Sub ctx original named ∧ Sub ctx named original := by
  subst slot
  rcases available with ⟨entry, bound⟩
  cases alias with
  | none =>
    exact ⟨.sub_refl_sel selected rfl found rfl (.hypothetical noRuntime rfl bound),
      .sub_refl_sel rfl selected rfl found (.hypothetical rfl noRuntime bound)⟩
  | some slot =>
    let selectedType : Typ slot := .TOnlySelection (.ref (P' := SerialParams slot) .only .same)
    let member : MemberType := ⟨runtime, uncaptured selectedType, selectedType⟩
    have has : Has ctx ⟨runtime, n, .ref carrier under, captured⟩ member.asType := .has_cap selected .empty found
    have hRt1 : Sub ctx (selection ⟨runtime, slot, .ref (P' := SerialParams slot) .only .same, .empty⟩)
        (selection ⟨.empty, slot, .ref (P' := SerialParams slot) .only .same, .empty⟩) :=
      .sub_refl_sel rfl rfl rfl rfl (.hypothetical noRuntime rfl bound)
    have hRt2 : Sub ctx (selection ⟨.empty, slot, .ref (P' := SerialParams slot) .only .same, .empty⟩)
        (selection ⟨runtime, slot, .ref (P' := SerialParams slot) .only .same, .empty⟩) :=
      .sub_refl_sel rfl rfl rfl rfl (.hypothetical rfl noRuntime bound)
    exact ⟨.sub_trans (.sub_sel1 has) hRt1, .sub_trans hRt2 (.sub_sel2 has)⟩

/-- Structural approximation of intersections between arbitrary runtimes. -/
private theorem directedAndRt {up ctx rt₁ rt₂ left₁ left₂ right₁ right₂ leftCap rightCap}
    (first : directed up ctx (.closure rt₁ ⟨m, left₁, leftCap⟩) (.closure rt₂ ⟨n, right₁, rightCap⟩))
    (second : directed up ctx (.closure rt₁ ⟨m, left₂, leftCap⟩) (.closure rt₂ ⟨n, right₂, rightCap⟩)) :
    directed up ctx (.closure rt₁ ⟨m, .TAnd left₁ left₂, leftCap⟩) (.closure rt₂ ⟨n, .TAnd right₁ right₂, rightCap⟩) := by
  cases up <;>
    exact .sub_trans .sub_and_open (.sub_trans (.sub_and2 (.sub_and11 first) (.sub_and12 second)) .sub_and_close)

/-- Structural approximation of unions between arbitrary runtimes. -/
private theorem directedOrRt {up ctx rt₁ rt₂ left₁ left₂ right₁ right₂ leftCap rightCap}
    (first : directed up ctx (.closure rt₁ ⟨m, left₁, leftCap⟩) (.closure rt₂ ⟨n, right₁, rightCap⟩))
    (second : directed up ctx (.closure rt₁ ⟨m, left₂, leftCap⟩) (.closure rt₂ ⟨n, right₂, rightCap⟩)) :
    directed up ctx (.closure rt₁ ⟨m, .TOr left₁ left₂, leftCap⟩) (.closure rt₂ ⟨n, .TOr right₁ right₂, rightCap⟩) := by
  cases up <;>
    exact .sub_trans .sub_or_open (.sub_trans (.sub_or1 (.sub_or21 first) (.sub_or22 second)) .sub_or_close)

/-- Structural approximation of functions with arbitrary runtimes, avoiding keys in `excluded`. -/
private theorem directedFunctionEx {up ctx} {left right : FunctionType} (excluded : List Nat)
    (domain : directed (!up) ctx left.inputType right.inputType)
    (body : ∀ (fresh : Nat) (_available : fresh ∉ excluded)
      (_leftFresh : left.runtime fresh = none) (_rightFresh : right.runtime fresh = none),
      directed up (ctx.set fresh (if up then right.inputType else left.inputType))
        (left.openOutput fresh) (right.openOutput fresh)) :
    directed up ctx left.asType right.asType := by
  cases up
  · exact .sub_all excluded domain (λ fresh avail rFresh lFresh => body fresh avail lFresh rFresh)
  · exact .sub_all excluded domain body

/-- Unpack `andThen` yielding `some value`. -/
private theorem andThenSome {T R : Type 2} {res : Rec.Outcome (Option T)} {value : R} {next}
    (found : andThen res next = .yield (some value)) :
    ∃ mid, res = .yield (some mid) ∧ next mid = .yield (some value) :=
  withResultSome found (by intro h; cases h)

/-- Unpack `Rec.Outcome.map (Option.map f)` yielding `some value`. -/
private theorem mapOptionSome {T R : Type 2} {res : Rec.Outcome (Option T)} {fn : (input : T) → R} {value}
    (found : res.map (Option.map fn) = .yield (some value)) :
    ∃ inner, res = .yield (some inner) ∧ fn inner = value := by
  cases hRes : res with
  | outOfFuel => rw [hRes] at found; cases found
  | yield opt =>
    rw [hRes] at found
    cases opt with
    | none => cases found
    | some inner => exact ⟨inner, rfl, Option.some.inj (Rec.Outcome.yield.inj found)⟩

/-- Setting an absent key preserves every existing lookup in `entries`. -/
private theorem natBindingsSetWeaken {α : Type 2} {entries : NatBindings α} {fresh entry index found}
    (absent : entries fresh = none) (has : entries index = some found) :
    (entries.set fresh entry) index = some found := by
  have ne : fresh ≠ index := λ eq => by rw [eq, has] at absent; cases absent
  simpa only [NatBindings.get, ite_eq_right ne] using has

/-- Extending a valid context with a fresh binding whose semantic type lies below the stripped entry. -/
private theorem ctxOkExtendSub {context targetCtx semNames semTarget fresh fresh' inputTyp semIn}
    (ok : ctxOk context targetCtx semNames semTarget)
    (freshAboveCtx : ∀ (index : Nat) (entry : CompilerTyp) (_found : context index = some entry),
      CompilerTyp.scopeIndex entry < fresh)
    (freshAboveInput : uncapturedOk (λ index => index < fresh) inputTyp)
    (inputExact : exactCaptures inputTyp) (freshAbsent : targetCtx fresh' = none)
    (semSub : Sub targetCtx semIn (stripped (ambientScope semNames semTarget) true inputTyp)) :
    ctxOk (context.set fresh inputTyp) (targetCtx.set fresh' semIn)
      (withSlot semNames fresh fresh') (max semTarget fresh') := by
  let targetCtx' := targetCtx.set fresh' semIn
  have hWeaken : ∀ (i : Nat) (e : SemTyp) (_f : targetCtx i = some e), targetCtx' i = some e :=
    λ _ _ f => natBindingsSetWeaken freshAbsent f
  refine ⟨?_, ?_, ?_⟩
  · intro index entry found
    by_cases same : fresh = index
    · subst index
      cases Option.some.inj (by simpa only [NatBindings.get, ↓reduceIte] using found)
      exact inputExact
    · exact ok.exact index entry (by simpa only [NatBindings.get, ite_eq_right same] using found)
  · intro index entry found
    by_cases same : fresh = index
    · subst index
      cases Option.some.inj (by simpa only [NatBindings.get, ↓reduceIte] using found)
      refine ⟨fresh', semIn, by simp [withSlot], Nat.le_max_right _ _, by simp [NatBindings.get], ?_⟩
      rcases inputTyp with ⟨iN, iVal, iCap⟩
      exact .sub_trans (subWeaken semSub hWeaken)
        (stripSub iVal iCap (ambientAgreementExtend ok ⟨iN, iVal, iCap⟩ freshAboveInput semIn) true false)
    · have hOld : context index = some entry := by simpa only [NatBindings.get, ite_eq_right same] using found
      obtain ⟨slot, sem, hN, hFits, hSem, hSub⟩ := ok.named index entry hOld
      have hEntryFit : CompilerTyp.scopeIndex entry < fresh := freshAboveCtx index entry hOld
      refine ⟨slot, sem, by simpa only [withSlot, ite_eq_right (Ne.symm same)] using hN,
        Nat.le_trans hFits (Nat.le_max_left _ _), hWeaken slot sem hSem, ?_⟩
      rcases entry with ⟨eN, eVal, eCap⟩
      have hShift : Sub targetCtx' (stripped (ambientScope semNames semTarget) true ⟨eN, eVal, eCap⟩)
          (stripped (ambientScope (withSlot semNames fresh fresh') (max semTarget fresh')) true ⟨eN, eVal, eCap⟩) :=
        stripSub eVal eCap (ambientAgreementExtend ok ⟨eN, eVal, eCap⟩ (uncapturedOkBelow hEntryFit) semIn) true false
      exact .sub_trans (subWeaken hSub hWeaken) hShift
  · intro index slot named
    by_cases same : index = fresh
    · subst index
      exact ⟨inputTyp, by simp [NatBindings.get]⟩
    · simp only [withSlot, ite_eq_right same] at named
      obtain ⟨entry, hOld⟩ := ok.onlyBound index slot named
      exact ⟨entry, by simpa only [NatBindings.get, ite_eq_right (Ne.symm same)] using hOld⟩

/-- Correspondence between the compiler's target quoting state and the semantic target closure. -/
private structure quoteDstOk (context : NatBindings CompilerTyp) (targetCtx : NatBindings SemTyp)
    (semNames : SlotMap) (semTarget target : Nat) (names : (index : Nat) → Nat)
    (targetCaptures : NatBindings CompilerTyp) (dstAliases : NatBindings (ULift.{2} Nat))
    (dstRt : ExeBindings) : Prop where
  ok : ctxOk context targetCtx semNames semTarget
  capExactBindings : ExactCapturesBindings targetCaptures
  ctxFit : ∀ (index : Nat) (entry : CompilerTyp) (_found : context index = some entry),
    names index ≤ target ∧
    ∃ (semSlot : Nat), semNames index = some semSlot ∧
      ((dstAliases (names index)).getD ⟨names index⟩).down = semSlot ∧
      dstRt semSlot = none
  capMap : ∀ (slot : Nat),
    match targetCaptures slot with
    | none =>
      ∀ (_le : slot ≤ target) (semSlot : Nat) (_named : semNames slot = some semSlot),
        ((dstAliases slot).getD ⟨slot⟩).down = semSlot ∧ dstRt semSlot = none
    | some entry =>
      ∃ (cKey semSlot : Nat), entry = CompilerTyp.memberAlias cKey ∧
        semNames cKey = some semSlot ∧ ((dstAliases slot).getD ⟨slot⟩).down = semSlot ∧
        dstRt semSlot = none

section

variable {context targetCtx semNames semTarget target targetCaptures dstAliases dstRt} {names : (index : Nat) → Nat}

/-- Any syntactic target type with `dstAliases` and `dstRt` lies below its covariant stripping under `targetCaptures`. -/
private theorem quoteDstTargetApprox
    (dst : quoteDstOk context targetCtx semNames semTarget target names targetCaptures dstAliases dstRt)
    (val : Typ target) :
    Sub targetCtx (.closure dstRt ⟨target, val, aliasCaptures dstAliases⟩)
      (stripped (ambientScope semNames semTarget) true ⟨target, val, targetCaptures⟩) := by
  have hAux : ∀ {idx} (v : Typ idx) (scope : StripScope) (raw : NatBindings CompilerTyp)
      (ctx : NatBindings SemTyp) (u : Bool)
      (_hAmb : ∀ (index slot : Nat) (_named : scope.names index = some slot),
        slot ≤ scope.target ∧ scope.aliases slot = none ∧ (∃ e, ctx slot = some e))
      (_hLocal : ∀ (index slot : Nat) (_loc : scope.locals index = some slot),
        slot ≤ scope.target ∧ ∃ (alias : Nat), raw index = some (CompilerTyp.memberAlias alias) ∧
          scope.aliases slot = some ⟨alias⟩ ∧ dstRt alias = none ∧ (∃ e, ctx alias = some e))
      (_hRem : ∀ (index : Nat) (_inScope : index ≤ idx) (_free : scope.locals index = none),
        raw index = (dstAliases index).map (λ a => CompilerTyp.memberAlias a.down) ∧
        match targetCaptures index with
        | none =>
          ∀ (semSlot : Nat) (_named : scope.names index = some semSlot),
            ((dstAliases index).getD ⟨index⟩).down = semSlot ∧ dstRt semSlot = none
        | some entry =>
          ∃ (cKey semSlot : Nat), entry = CompilerTyp.memberAlias cKey ∧
            scope.names cKey = some semSlot ∧ ((dstAliases index).getD ⟨index⟩).down = semSlot ∧
            dstRt semSlot = none),
      directed u ctx (.closure dstRt ⟨idx, v, raw⟩) (stripped scope u ⟨idx, v, targetCaptures⟩) := by
    intro idx v
    induction hDepth : stripDepth v (λ _ => .only) using Nat.strongRecOn generalizing idx with
    | ind depth ih =>
      intro scope raw ctx u hAmb hLocal hRem
      match v with
      | .TTop => simp only [stripped, stripTyp]; cases u <;> exact .sub_top _
      | .TBot => simp only [stripped, stripTyp]; cases u <;> exact .sub_bot _
      | .TLit => simp only [stripped, stripTyp]; cases u <;> exact .sub_lit
      | .TAnd first second =>
        have h1 := ih (stripDepth first (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega)
          first rfl scope raw ctx u hAmb hLocal hRem
        have h2 := ih (stripDepth second (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega)
          second rfl scope raw ctx u hAmb hLocal hRem
        simpa only [stripped, stripTyp] using directedAndRt h1 h2
      | .TOr first second =>
        have h1 := ih (stripDepth first (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega)
          first rfl scope raw ctx u hAmb hLocal hRem
        have h2 := ih (stripDepth second (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega)
          second rfl scope raw ctx u hAmb hLocal hRem
        simpa only [stripped, stripTyp] using directedOrRt h1 h2
      | .TOnlyMember lower upper =>
        have lo := ih (stripDepth lower (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega)
          lower rfl scope raw ctx (!u) hAmb hLocal hRem
        have hi := ih (stripDepth upper (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega)
          upper rfl scope raw ctx u hAmb hLocal hRem
        let l : MemberType := ⟨dstRt, ⟨idx, lower, raw⟩, upper⟩
        let r : MemberType := ⟨.empty, ⟨scope.target, stripTyp (!u) scope.names scope.target scope.locals
          ⟨idx, lower, targetCaptures⟩, aliasCaptures scope.aliases⟩,
          stripTyp u scope.names scope.target scope.locals ⟨idx, upper, targetCaptures⟩⟩
        simpa only [stripped, stripTyp, l, r, MemberType.asType] using directedMember (left := l) (right := r) lo hi
      | .TFn input (.mk body) =>
        have hDepthEq : depth = max (stripDepth input (λ _ => .only)) (stripDepth (body .only) (λ _ => .only)) + 1 :=
          hDepth.symm
        rw [strippedFn]
        apply directedFunctionEx (left := ⟨dstRt, ⟨idx, input, raw⟩, .mk body⟩)
          (right := stripFunction scope u ⟨idx, input, targetCaptures⟩ (body .only)) (bindingKeys dstRt)
        · exact ih (stripDepth input (λ _ => .only)) (by omega) input rfl scope raw ctx (!u) hAmb hLocal hRem
        · intro fresh _ hDstFresh _
          generalize (if u then _ else _) = nextIn
          have hAmb' : ∀ (index slot : Nat) (_named : (scope.under (idx + 1) fresh).names index = some slot),
              slot ≤ (scope.under (idx + 1) fresh).target ∧ (scope.under (idx + 1) fresh).aliases slot = none ∧
                (∃ e, (ctx.set fresh nextIn) slot = some e) := by
            intro index slot named
            obtain ⟨fits, absent, pres⟩ := hAmb index slot named
            exact ⟨Nat.le_succ_of_le fits, by
              simpa only [StripScope.under, NatBindings.get, ite_eq_right (by omega : scope.target + 1 ≠ slot)] using absent,
              keyStillPresent pres fresh nextIn⟩
          have hLocal' : ∀ (index slot : Nat) (_loc : (scope.under (idx + 1) fresh).locals index = some slot),
              slot ≤ (scope.under (idx + 1) fresh).target ∧ ∃ (alias : Nat),
                (raw.set (idx + 1) (CompilerTyp.memberAlias fresh)) index = some (CompilerTyp.memberAlias alias) ∧
                (scope.under (idx + 1) fresh).aliases slot = some ⟨alias⟩ ∧ dstRt alias = none ∧
                (∃ e, (ctx.set fresh nextIn) alias = some e) := by
            intro index slot loc
            by_cases atB : index = idx + 1
            · simp only [StripScope.under, withSlot, atB, ↓reduceIte, Option.some.injEq] at loc
              subst slot
              exact ⟨Nat.le_refl _, fresh, by simp [NatBindings.get, atB], by simp [StripScope.under, NatBindings.get],
                hDstFresh, nextIn, by simp [NatBindings.get]⟩
            · simp only [StripScope.under, withSlot, ite_eq_right atB] at loc
              obtain ⟨fits, alias, found, named, noRt, pres⟩ := hLocal index slot loc
              exact ⟨Nat.le_succ_of_le fits, alias, by
                simpa only [NatBindings.get, ite_eq_right (Ne.symm atB)] using found, by
                simpa only [StripScope.under, NatBindings.get, ite_eq_right (by omega : scope.target + 1 ≠ slot)] using named,
                noRt, keyStillPresent pres fresh nextIn⟩
          have hRem' : ∀ (index : Nat) (_inScope : index ≤ idx + 1)
              (_free : (scope.under (idx + 1) fresh).locals index = none),
              (raw.set (idx + 1) (CompilerTyp.memberAlias fresh)) index =
                (dstAliases index).map (λ a => CompilerTyp.memberAlias a.down) ∧
              match targetCaptures index with
              | none =>
                ∀ (semSlot : Nat) (_named : (scope.under (idx + 1) fresh).names index = some semSlot),
                  ((dstAliases index).getD ⟨index⟩).down = semSlot ∧ dstRt semSlot = none
              | some entry =>
                ∃ (cKey semSlot : Nat), entry = CompilerTyp.memberAlias cKey ∧
                  (scope.under (idx + 1) fresh).names cKey = some semSlot ∧
                  ((dstAliases index).getD ⟨index⟩).down = semSlot ∧ dstRt semSlot = none := by
            intro index inS free
            by_cases atB : index = idx + 1
            · simp [StripScope.under, withSlot, atB] at free
            · simp only [StripScope.under, withSlot, ite_eq_right atB] at free
              obtain ⟨hRaw, hCap⟩ := hRem index (by omega) free
              exact ⟨by simpa only [NatBindings.get, ite_eq_right (Ne.symm atB)] using hRaw, hCap⟩
          exact ih (stripDepth (body .only) (λ _ => .only)) (by omega) (body .only) rfl
            (scope.under (idx + 1) fresh) (raw.set (idx + 1) (CompilerTyp.memberAlias fresh)) (ctx.set fresh nextIn)
            u hAmb' hLocal' hRem'
      | .TOnlySelection owner =>
        cases owner with
        | val value =>
          cases value with
          | onlyTypeDef body =>
            have has : Has ctx ⟨dstRt, idx, .val (.onlyTypeDef body), raw⟩
                (MemberType.asType ⟨dstRt, ⟨idx, body, raw⟩, body⟩) := .has_mem body
            simpa only [stripped, stripTyp, selection] using
              directedVia ⟨.sub_sel1 has, .sub_sel2 has⟩
                (ih (stripDepth body (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega)
                  body rfl scope raw ctx u hAmb hLocal hRem)
          | _ =>
            simpa only [stripped, stripTyp] using opaqueApprox ctx u scope.target (aliasCaptures scope.aliases) _
        | ref carrier under =>
          cases hLoc : scope.locals under.sourceIndex.down with
          | some slot =>
            obtain ⟨fits, alias, found, named, noRt, pres⟩ := hLocal _ slot hLoc
            obtain ⟨newUnder, rebuilt, selected⟩ := referenceFound fits
            simp only [stripped, stripTyp, hLoc, stripRefFound rebuilt]
            have orig := referenceAliasRt (alias := some alias) (carrier := carrier)
              rfl found rfl noRt pres
            have mapped := referenceAlias (source := SerialParams slot) (carrier := .only) selected
              (aliasCapturesGet scope.aliases slot) (by simp [named]) pres
            cases u
            · exact .sub_trans mapped.1 orig.2
            · exact .sub_trans orig.1 mapped.2
          | none =>
            obtain ⟨hRaw, hCap⟩ := hRem _ (underIndexLe under rfl) hLoc
            have hRaw' : raw under.sourceIndex.down =
                ((dstAliases under.sourceIndex.down).map ULift.down).map CompilerTyp.memberAlias := by
              rw [hRaw]
              cases dstAliases under.sourceIndex.down <;> rfl
            have hClose : ∀ (semSlot : Nat) {newUnder : (SerialParams semSlot).Under (SerialParams scope.target)}
                (_selected : newUnder.sourceIndex.down = semSlot)
                (_hId : ((dstAliases under.sourceIndex.down).getD ⟨under.sourceIndex.down⟩).down = semSlot)
                (_hNoRt : dstRt semSlot = none) (_absent : scope.aliases semSlot = none)
                (_pres : ∃ e, ctx semSlot = some e),
                directed u ctx (selection ⟨dstRt, idx, .ref carrier under, raw⟩)
                  (selection ⟨.empty, scope.target, .ref (P' := SerialParams semSlot) .only newUnder,
                    aliasCaptures scope.aliases⟩) := by
              intro semSlot newUnder selected hId hNoRt absent pres
              have hId' : ((dstAliases under.sourceIndex.down).map ULift.down).getD under.sourceIndex.down = semSlot := by
                cases hD : dstAliases under.sourceIndex.down <;> simp [hD] at hId ⊢ <;> exact hId
              have orig := referenceAliasRt (carrier := carrier) rfl hRaw' hId' hNoRt pres
              have mapped := referenceAlias (source := SerialParams semSlot) (carrier := .only) selected
                (aliasCapturesGet scope.aliases semSlot) (by simp [absent]) pres
              cases u
              · exact .sub_trans mapped.1 orig.2
              · exact .sub_trans orig.1 mapped.2
            cases hTC : targetCaptures.get under.sourceIndex.down with
            | none =>
              rw [hTC] at hCap
              dsimp only [stripped]
              rw [stripTyp]
              simp only [hLoc]
              rw [hTC]
              cases hN : scope.names under.sourceIndex.down with
              | none => exact opaqueApprox ctx u scope.target (aliasCaptures scope.aliases) _
              | some semSlot =>
                obtain ⟨hId, hNoRt⟩ := hCap semSlot hN
                obtain ⟨fits, absent, pres⟩ := hAmb _ semSlot hN
                obtain ⟨newUnder, rebuilt, selected⟩ := referenceFound fits
                rw [stripRefFound rebuilt]
                exact hClose semSlot selected hId hNoRt absent pres
            | some entry =>
              rw [hTC] at hCap
              obtain ⟨cKey, semSlot, rfl, hN, hId, hNoRt⟩ := hCap
              obtain ⟨fits, absent, pres⟩ := hAmb cKey semSlot hN
              obtain ⟨newUnder, rebuilt, selected⟩ := referenceFound fits
              dsimp only [stripped]
              rw [stripTyp]
              simp only [hLoc]
              rw [hTC]
              dsimp only [CompilerTyp.memberAlias, CompilerTyp.exactMember]
              rw [stripTyp]
              simp only [NatBindings.get, Parameters.Under.sourceIndex, hN, stripRefFound rebuilt]
              exact hClose semSlot selected hId hNoRt absent pres
  refine hAux val (ambientScope semNames semTarget) (aliasCaptures dstAliases) targetCtx true ?_ (λ _ _ h => by cases h) ?_
  · intro index slot named
    obtain ⟨entry, hC⟩ := dst.ok.onlyBound index slot named
    obtain ⟨slot', sem, hN', fits, hSem, _⟩ := dst.ok.named index entry hC
    cases Option.some.inj (named.symm.trans hN')
    exact ⟨fits, rfl, sem, hSem⟩
  · intro index inS _
    refine ⟨?_, ?_⟩
    · rw [aliasCapturesGet]
      cases dstAliases index <;> rfl
    · have hM := dst.capMap index
      cases hTC : targetCaptures index with
      | none =>
        rw [hTC] at hM
        exact hM inS
      | some entry =>
        rw [hTC] at hM
        exact hM

/-- Extending `quoteDstOk` when quoting enters a function binder. -/
private theorem quoteDstOkExtend
    (dst : quoteDstOk context targetCtx semNames semTarget target names targetCaptures dstAliases dstRt)
    {fresh freshSem semIn} (input : Typ target)
    (freshAboveCtx : CompilerTyp.bindingIndex context < fresh)
    (freshAboveTarget : max target (CompilerTyp.bindingIndex targetCaptures) < fresh)
    (freshAbsent : targetCtx freshSem = none) (dstRtFresh : dstRt freshSem = none)
    (semSub : Sub targetCtx semIn (stripped (ambientScope semNames semTarget) true ⟨target, input, targetCaptures⟩)) :
    quoteDstOk (context.set fresh ⟨target, input, targetCaptures⟩) (targetCtx.set freshSem semIn)
      (withSlot semNames fresh freshSem) (max semTarget freshSem) (target + 1)
      (λ index => if index == fresh then target + 1 else names index)
      (targetCaptures.set (target + 1) (CompilerTyp.memberAlias fresh))
      (dstAliases.set (target + 1) ⟨freshSem⟩) dstRt := by
  have hScopeFit : CompilerTyp.scopeIndex ⟨target, input, targetCaptures⟩ < fresh := by
    rw [CompilerTyp.scopeIndex]
    exact freshAboveTarget
  have ok' := ctxOkExtendSub dst.ok (λ _ _ hOld => Nat.lt_of_le_of_lt (lookupLimits hOld).2.1 freshAboveCtx)
    (uncapturedOkBelow hScopeFit) dst.capExactBindings freshAbsent semSub
  refine ⟨ok', .set dst.capExactBindings .empty, ?_, ?_⟩
  · intro index entry found
    by_cases same : fresh = index
    · subst index
      simp only [beq_self_eq_true, ↓reduceIte]
      refine ⟨Nat.le_refl _, freshSem, by simp [withSlot], by simp [NatBindings.get], dstRtFresh⟩
    · have hOld : context index = some entry := by simpa only [NatBindings.get, ite_eq_right same] using found
      obtain ⟨hFit, semSlot, hN, hId, hNoRt⟩ := dst.ctxFit index entry hOld
      have neTop : target + 1 ≠ names index := by omega
      have hBeq : (index == fresh) = false := beq_false_of_ne (Ne.symm same)
      simp only [hBeq, Bool.false_eq_true, ↓reduceIte]
      refine ⟨Nat.le_succ_of_le hFit, semSlot, ?_, ?_, hNoRt⟩
      · simpa only [withSlot, ite_eq_right (Ne.symm same)] using hN
      · simp only [NatBindings.get, ite_eq_right neTop]
        exact hId
  · intro slot
    by_cases atTop : target + 1 = slot
    · subst slot
      simp only [NatBindings.get, ↓reduceIte]
      exact ⟨fresh, freshSem, rfl, by simp [withSlot], rfl, dstRtFresh⟩
    · simp only [NatBindings.get, ite_eq_right atTop]
      have hM := dst.capMap slot
      cases hTC : targetCaptures slot with
      | none =>
        rw [hTC] at hM
        intro leTop semSlot named
        have leOld : slot ≤ target := by omega
        have neFresh : slot ≠ fresh := by omega
        simp only [withSlot, ite_eq_right neFresh] at named
        exact hM leOld semSlot named
      | some entry =>
        rw [hTC] at hM
        obtain ⟨cKey, semSlot, hEq, hN, hId, hNoRt⟩ := hM
        have hLim := (lookupLimits hTC).2.1
        rw [hEq, CompilerTyp.memberAlias, CompilerTyp.exactMember, CompilerTyp.scopeIndex, CompilerTyp.bindingIndex] at hLim
        simp only [Nat.max_zero] at hLim
        have neFresh : cKey ≠ fresh := by omega
        exact ⟨cKey, semSlot, hEq, by simpa only [withSlot, ite_eq_right neFresh] using hN, hId, hNoRt⟩

/-- Weakening `quoteDstOk` with an extra semantic binding at an absent key. -/
private theorem quoteDstOkWeaken
    (dst : quoteDstOk context targetCtx semNames semTarget target names targetCaptures dstAliases dstRt)
    {fresh sem} (absent : targetCtx fresh = none) :
    quoteDstOk context (targetCtx.set fresh sem) semNames semTarget target names targetCaptures dstAliases dstRt := by
  refine ⟨⟨dst.ok.exact, ?_, dst.ok.onlyBound⟩, dst.capExactBindings, dst.ctxFit, dst.capMap⟩
  intro index entry found
  obtain ⟨slot, s, hN, fits, hS, hSub⟩ := dst.ok.named index entry found
  exact ⟨slot, s, hN, fits, natBindingsSetWeaken absent hS, subWeaken hSub (λ _ _ f => natBindingsSetWeaken absent f)⟩

/-- Unpack an uncaptured reference branch of `quoteType.visit` yielding `some res`. -/
private theorem quoteRefSelection {ctxEntry idx} {res : Typ target}
    (hQ : (if (CompilerTyp.declaredMember ctxEntry).isSome then
        .yield ((reference target (names idx)).map .TOnlySelection)
      else andThen (CompilerTyp.memberBounds ctxEntry context context fuel)
        (λ _ => .yield ((reference target (names idx)).map .TOnlySelection))) = .yield (some res)) :
    (reference target (names idx)).map .TOnlySelection = some res := by
  by_cases hDecl : (CompilerTyp.declaredMember ctxEntry).isSome = true
  · simp only [hDecl, ↓reduceIte] at hQ
    exact Rec.Outcome.yield.inj hQ
  · simp only [hDecl, Bool.false_eq_true, ↓reduceIte] at hQ
    obtain ⟨_, _, hSel⟩ := andThenSome hQ
    exact Rec.Outcome.yield.inj hSel

/-- Resolve an uncaptured contextual reference in the destination scope to its semantic slot. -/
private theorem quoteDstRef
    (dst : quoteDstOk context targetCtx semNames semTarget target names targetCaptures dstAliases dstRt)
    {index ctxEntry res}
    (hCtx : context index = some ctxEntry)
    (hRef : (reference target (names index)).map .TOnlySelection = some res) :
    ∃ semSlot, semNames index = some semSlot ∧
      let named := selection ⟨.empty, semSlot, .ref (P' := SerialParams semSlot) .only .same, .empty⟩
      Sub targetCtx (.closure dstRt ⟨target, res, aliasCaptures dstAliases⟩) named ∧
      Sub targetCtx named (.closure dstRt ⟨target, res, aliasCaptures dstAliases⟩) := by
  obtain ⟨hFit, semSlot, hSemN, hDstId, hDstNoRt⟩ := dst.ctxFit index ctxEntry hCtx
  obtain ⟨dstUnder, dstRefFound, dstSlot⟩ := referenceFound hFit
  rw [dstRefFound] at hRef
  cases Option.some.inj hRef
  obtain ⟨_, sem, hN', _, hSemCtx, _⟩ := dst.ok.named index ctxEntry hCtx
  cases Option.some.inj (hSemN.symm.trans hN')
  have hDstId' : ((dstAliases (names index)).map ULift.down).getD (names index) = semSlot := by
    cases hD : dstAliases (names index) <;> simp [hD] at hDstId ⊢ <;> exact hDstId
  exact ⟨semSlot, hSemN, referenceAliasRt (source := SerialParams (names index))
    (carrier := .only) dstSlot (aliasCapturesGet dstAliases _) hDstId' hDstNoRt ⟨sem, hSemCtx⟩⟩

/-- Stripping `memberAlias cKey` in the ambient scope equates it with its semantic slot `semSlot`. -/
private theorem strippedMemberAlias {cKey semSlot dir}
    (ok : ctxOk context targetCtx semNames semTarget) (named : semNames cKey = some semSlot) :
    let s := stripped (ambientScope semNames semTarget) dir
      ⟨cKey, .TOnlySelection (.ref (P' := SerialParams cKey) .only .same), .empty⟩
    let slot := selection ⟨.empty, semSlot, .ref (P' := SerialParams semSlot) .only .same, .empty⟩
    Sub targetCtx s slot ∧ Sub targetCtx slot s := by
  obtain ⟨cE, hC⟩ := ok.onlyBound cKey semSlot named
  obtain ⟨semSlot', sem, hN', hFits, hSemCtx, _⟩ := ok.named cKey cE hC
  cases Option.some.inj (named.symm.trans hN')
  obtain ⟨ambUnder, ambRefFound, ambSlotEq⟩ := referenceFound hFits
  have hFrom := referenceAlias (source := SerialParams semSlot) (carrier := .only) ambSlotEq
    (aliasCapturesGet (ambientScope semNames semTarget).aliases semSlot)
    (by simp [ambientScope, NatBindings.get]) ⟨sem, hSemCtx⟩
  dsimp only [stripped]
  rw [stripTyp]
  simpa only [selection, ambientScope, NatBindings.get, Parameters.Under.sourceIndex, named,
    stripRefFound ambRefFound] using hFrom

end

/-- Source-side invariant for `quoteType.visit` with `imports = none`. -/
private structure quoteSrcOk (context : NatBindings CompilerTyp) (targetCtx : NatBindings SemTyp)
    (semNames : SlotMap) (semTarget : Nat) (srcScope : StripScope) (srcN : Nat)
    (captured : NatBindings CompilerTyp) (avoiding : Option Nat) : Prop where
  avoidBound : ∀ (av : Nat) (_eq : avoiding = some av), av ≤ srcN
  freeMatches : ∀ (index : Nat) (_inScope : index ≤ srcN) (entry : CompilerTyp)
      (_found : context index = some entry) (_unshadowed : captured index = none),
    ∃ (slot : Nat), srcScope.names index = some slot ∧ slot ≤ srcScope.target ∧
      srcScope.aliases slot = none ∧ semNames index = some slot
  localMatches : ∀ (index : Nat),
    match captured index with
    | none => srcScope.locals index = none
    | some entry =>
      if avoiding = some index then
        exactCaptures entry ∧
        ∃ (localSlot argSem : Nat),
          srcScope.locals index = some localSlot ∧ localSlot ≤ srcScope.target ∧
          srcScope.aliases localSlot = some ⟨argSem⟩ ∧
          targetCtx argSem = some (.closure .empty entry) ∧
          Sub targetCtx (.closure .empty entry) (stripped (ambientScope semNames semTarget) true entry)
      else
        ∃ (m : Nat) (body : Typ m) (cap : NatBindings CompilerTyp),
          entry = ⟨m, .TOnlyMember body body, cap⟩ ∧ ExactCapturesBindings cap ∧
          match srcScope.locals index with
          | none =>
            ∀ (k : Nat) (_inKey : k ≤ CompilerTyp.scopeIndex entry),
              pairedSlots targetCtx { srcScope with locals := λ _ => none } (ambientScope semNames semTarget)
                (srcScope.names k) (semNames k)
          | some localSlot =>
            localSlot ≤ srcScope.target ∧
            ∃ (cKey semSlot : Nat),
              entry = CompilerTyp.memberAlias cKey ∧
              semNames cKey = some semSlot ∧
              ((srcScope.aliases localSlot).getD ⟨localSlot⟩).down = semSlot

/-- Updating `captured` at a key already bound in `locals` does not change `stripTyp`. -/
private theorem stripTypSetLocal {up names target locals idx key entry}
    (v : Typ idx) (captured : NatBindings CompilerTyp)
    (bound : ∃ slot, locals key = some slot) :
    stripTyp up names target locals ⟨idx, v, captured.set key entry⟩ =
      stripTyp up names target locals ⟨idx, v, captured⟩ := by
  induction hDepth : stripDepth v (λ _ => .only) using Nat.strongRecOn generalizing up target locals idx with
  | ind depth ih =>
    match v with
    | .TTop => simp only [stripTyp]; rfl
    | .TBot => simp only [stripTyp]; rfl
    | .TLit => simp only [stripTyp]; rfl
    | .TAnd l r =>
      rw [stripTyp, stripTyp,
        ih (stripDepth l (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega) l bound rfl,
        ih (stripDepth r (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega) r bound rfl]
    | .TOr l r =>
      rw [stripTyp, stripTyp,
        ih (stripDepth l (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega) l bound rfl,
        ih (stripDepth r (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega) r bound rfl]
    | .TOnlyMember lo hi =>
      rw [stripTyp, stripTyp,
        ih (stripDepth lo (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega) lo bound rfl,
        ih (stripDepth hi (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega) hi bound rfl]
    | .TFn input (.mk body) =>
      have hDepthEq : depth = max (stripDepth input (λ _ => .only)) (stripDepth (body .only) (λ _ => .only)) + 1 :=
        hDepth.symm
      have bound' : ∃ slot, withSlot locals (idx + 1) (target + 1) key = some slot := by
        by_cases hEq : key = idx + 1
        · exact ⟨target + 1, by simp [withSlot, hEq]⟩
        · simpa only [withSlot, ite_eq_right hEq] using bound
      have hUnf : ∀ (c : NatBindings CompilerTyp),
          stripTyp up names target locals ⟨idx, .TFn input (.mk body), c⟩ =
            .TFn (stripTyp (!up) names target locals ⟨idx, input, c⟩)
              (.mk (λ _ => stripTyp up names (target + 1) (withSlot locals (idx + 1) (target + 1))
                ⟨idx + 1, body .only, c⟩)) := λ _ => by (conv => lhs; rw [stripTyp.eq_def]); rfl
      rw [hUnf, hUnf, ih (stripDepth input (λ _ => .only)) (by omega) input bound rfl]
      congr 1; congr 1; funext _
      exact ih (stripDepth (body .only) (λ _ => .only)) (by omega) (body .only) bound' rfl
    | .TOnlySelection owner =>
      cases owner with
      | val value =>
        cases value with
        | onlyTypeDef inner =>
          conv => lhs; rw [stripTyp]
          conv => rhs; rw [stripTyp]
          exact ih (stripDepth inner (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega) inner bound rfl
        | _ => simp only [stripTyp]; rfl
      | ref carrier under =>
        conv => lhs; rw [stripTyp]
        conv => rhs; rw [stripTyp]
        by_cases hSame : key = under.sourceIndex.down
        · subst hSame
          obtain ⟨slot, hLoc⟩ := bound
          simp only [hLoc]
          rfl
        · have hCapEq : (captured.set key entry).get under.sourceIndex.down = captured.get under.sourceIndex.down := by
            rw [NatBindings.get, ite_eq_right hSame]
          cases hLoc : locals under.sourceIndex.down with
          | some _ => simp only; rfl
          | none =>
            simp only
            rw [hCapEq]

/-- Build `quoteSrcOk` for an exact-capture type with `avoiding = none` at the ambient scope. -/
private theorem quoteSrcOkExact {context targetCtx semNames semTarget srcN captured}
    (ok : ctxOk context targetCtx semNames semTarget) (exact : ExactCapturesBindings captured) :
    quoteSrcOk context targetCtx semNames semTarget (ambientScope semNames semTarget) srcN captured none := by
  refine ⟨(λ _ h => by cases h), ?_, ?_⟩
  · intro index _ entry found _
    obtain ⟨slot, _, hN, fits, _, _⟩ := ok.named index entry found
    exact ⟨slot, hN, fits, rfl, hN⟩
  · intro index
    cases hC : captured index with
    | none => rfl
    | some entry =>
      simp only [reduceCtorEq, ↓reduceIte]
      obtain ⟨scope, body, cap, hEq, hCap⟩ := exactLookup exact hC
      refine ⟨scope, body, cap, hEq, hCap, λ k _ => ?_⟩
      dsimp only [ambientScope]
      cases hN : semNames k with
      | none => exact .absent
      | some slot =>
        obtain ⟨e, hCtx⟩ := ok.onlyBound k slot hN
        obtain ⟨slot', sem, hN', fits, hSem, _⟩ := ok.named k e hCtx
        cases Option.some.inj (hN.symm.trans hN')
        exact .present fits fits rfl ⟨sem, by simpa [ambientScope, NatBindings.get] using hSem⟩

/-- Extending `quoteSrcOk` when `quoteType.visit` enters a function binder. -/
private theorem quoteSrcOkExtend {context targetCtx semNames semTarget srcScope srcN captured avoiding}
    (ok : ctxOk context targetCtx semNames semTarget)
    (src : quoteSrcOk context targetCtx semNames semTarget srcScope srcN captured avoiding)
    {fresh freshSem inputTyp semIn}
    (freshAboveSrc : srcN < fresh)
    (freshAboveCap : CompilerTyp.bindingIndex captured < fresh)
    (freshAbsent : targetCtx freshSem = none) :
    quoteSrcOk (context.set fresh inputTyp) (targetCtx.set freshSem semIn)
      (withSlot semNames fresh freshSem) (max semTarget freshSem)
      (srcScope.under (srcN + 1) freshSem) (srcN + 1)
      (captured.set (srcN + 1) (CompilerTyp.memberAlias fresh)) avoiding := by
  have hWeakenCtx : ∀ (k : Nat) (e : SemTyp) (_f : targetCtx k = some e),
      (targetCtx.set freshSem semIn) k = some e :=
    λ _ _ f => natBindingsSetWeaken freshAbsent f
  refine ⟨λ av eq => Nat.le_succ_of_le (src.avoidBound av eq), ?_, ?_⟩
  · intro index inS entry found unsh
    by_cases atB : srcN + 1 = index
    · subst index
      simp [NatBindings.get] at unsh
    · have inOld : index ≤ srcN := by omega
      have neFresh : fresh ≠ index := by omega
      have hOldCtx : context index = some entry := by simpa only [NatBindings.get, ite_eq_right neFresh] using found
      have hOldCap : captured index = none := by simpa only [NatBindings.get, ite_eq_right atB] using unsh
      obtain ⟨slot, hN, fits, absent, hSemN⟩ := src.freeMatches index inOld entry hOldCtx hOldCap
      have neTop : srcScope.target + 1 ≠ slot := by omega
      exact ⟨slot, hN, Nat.le_succ_of_le fits,
        by simpa only [StripScope.under, NatBindings.get, ite_eq_right neTop] using absent,
        by simpa only [withSlot, ite_eq_right (Ne.symm neFresh)] using hSemN⟩
  · intro index
    by_cases atB : srcN + 1 = index
    · subst index
      simp only [NatBindings.get, ↓reduceIte]
      have notAv : avoiding ≠ some (srcN + 1) := by
        intro eq
        have hLe := src.avoidBound (srcN + 1) eq
        omega
      simp only [notAv, ↓reduceIte]
      refine ⟨fresh, .TOnlySelection (.ref (P' := SerialParams fresh) .only .same), .empty, rfl, .empty, ?_⟩
      simp only [StripScope.under, withSlot, ↓reduceIte]
      exact ⟨Nat.le_refl _, fresh, freshSem, rfl, by simp, by simp [NatBindings.get]⟩
    · simp only [NatBindings.get, ite_eq_right atB]
      have hM := src.localMatches index
      cases hC : captured index with
      | none =>
        rw [hC] at hM
        simp only [StripScope.under, withSlot, ite_eq_right (Ne.symm atB)]
        exact hM
      | some entry =>
        rw [hC] at hM
        by_cases isAv : avoiding = some index
        · simp only [isAv, ↓reduceIte] at hM ⊢
          obtain ⟨eEx, localSlot, argSem, hLoc, fits, hAl, hArg, hArgSub⟩ := hM
          have neTop : srcScope.target + 1 ≠ localSlot := by omega
          have hEntryFit : CompilerTyp.scopeIndex entry < fresh :=
            Nat.lt_of_le_of_lt (lookupLimits hC).2.1 freshAboveCap
          refine ⟨eEx, localSlot, argSem,
            by simpa only [StripScope.under, withSlot, ite_eq_right (Ne.symm atB)] using hLoc,
            Nat.le_succ_of_le fits,
            by simpa only [StripScope.under, NatBindings.get, ite_eq_right neTop] using hAl,
            hWeakenCtx argSem _ hArg, ?_⟩
          rcases entry with ⟨eN, eVal, eCap⟩
          have hShift := stripSub eVal eCap
            (ambientAgreementExtend (fresh' := freshSem) ok ⟨eN, eVal, eCap⟩ (uncapturedOkBelow hEntryFit) semIn) true false
          exact .sub_trans (subWeaken hArgSub hWeakenCtx) hShift
        · simp only [isAv, ↓reduceIte] at hM ⊢
          obtain ⟨sc, body, cap, hEq, hCap, hLocCase⟩ := hM
          refine ⟨sc, body, cap, hEq, hCap, ?_⟩
          simp only [StripScope.under, withSlot, ite_eq_right (Ne.symm atB)]
          cases hLoc : srcScope.locals index with
          | none =>
            rw [hLoc] at hLocCase
            intro k inKey
            have hLim := (lookupLimits hC).2.1
            have neFresh : k ≠ fresh := by omega
            have p := hLocCase k inKey
            dsimp only [StripScope.under, ambientScope] at p ⊢
            simp only [ite_eq_right neFresh]
            generalize srcScope.names k = a at p ⊢
            generalize semNames k = b at p ⊢
            cases p with
            | absent => exact .absent
            | present f1 f2 id pres =>
              rename_i lSlot rSlot
              dsimp only at f1 f2
              have neL : srcScope.target + 1 ≠ lSlot := by omega
              refine .present (Nat.le_succ_of_le f1) (Nat.le_trans f2 (Nat.le_max_left _ _)) ?_
                (keyStillPresent pres freshSem semIn)
              simpa only [NatBindings.get, ite_eq_right neL] using id
          | some localSlot =>
            rw [hLoc] at hLocCase
            obtain ⟨fits, cKey, semSlot, hAlEq, hN, hId⟩ := hLocCase
            have hLim := (lookupLimits hC).2.1
            rw [hAlEq, CompilerTyp.memberAlias, CompilerTyp.exactMember, CompilerTyp.scopeIndex, CompilerTyp.bindingIndex] at hLim
            simp only [Nat.max_zero] at hLim
            have neFresh : cKey ≠ fresh := by omega
            have neTop : srcScope.target + 1 ≠ localSlot := by omega
            refine ⟨Nat.le_succ_of_le fits, cKey, semSlot, hAlEq,
              by simpa only [withSlot, ite_eq_right neFresh] using hN, ?_⟩
            simpa only [NatBindings.get, ite_eq_right neTop] using hId

/-- Validation either returns `val` unchanged or (when contravariant avoidance is active) collapses to `.TBot`. -/
private theorem quoteValidateCases {context target targetCaptures avoiding covariant val res}
    (hValid : (if (avoiding : Option Nat).isNone || covariant then .yield (some val) else
      withResult (CompilerTyp.memberBounds ⟨target, val, targetCaptures⟩ context context fuel) (some val)
        (λ (lower, upper) => (lower.subtype upper context fuel).map
          (λ accepted => some (if accepted then val else .TBot)))) = .yield (some res)) :
    res = val ∨ (res = .TBot ∧ avoiding.isNone = false ∧ covariant = false) := by
  by_cases hPass : (avoiding.isNone || covariant) = true
  · simp only [hPass, ↓reduceIte] at hValid
    exact .inl (Option.some.inj (Rec.Outcome.yield.inj hValid)).symm
  · simp only [hPass, Bool.false_eq_true, ↓reduceIte] at hValid
    have hAvSome : avoiding.isNone = false := by cases avoiding <;> simp at hPass ⊢
    have hCovFalse : covariant = false := by cases covariant <;> simp at hPass ⊢
    unfold withResult at hValid
    cases hMb : CompilerTyp.memberBounds ⟨target, val, targetCaptures⟩ context context fuel with
    | outOfFuel => rw [hMb] at hValid; cases hValid
    | yield opt =>
      rw [hMb] at hValid
      cases opt with
      | none => exact .inl (Option.some.inj (Rec.Outcome.yield.inj hValid)).symm
      | some iv =>
        rcases iv with ⟨lo, hi⟩
        dsimp only [Rec.Outcome.flatMap, Option.elim] at hValid
        cases hSub : lo.subtype hi context fuel with
        | outOfFuel => rw [hSub] at hValid; cases hValid
        | yield acc =>
          rw [hSub] at hValid
          cases acc
          · exact .inr ⟨(Option.some.inj (Rec.Outcome.yield.inj hValid)).symm, hAvSome, hCovFalse⟩
          · exact .inl (Option.some.inj (Rec.Outcome.yield.inj hValid)).symm

/-- Contravariant validation either preserves `val` or replaces it with `.TBot` (sound in contravariant position). -/
private theorem quoteValidateSound {context targetCtx target targetCaptures dstAliases dstRt lhs}
    {avoiding covariant dir val res}
    (hDir : (avoiding : Option Nat) = none ∨ dir = covariant)
    (hVal : directed dir targetCtx lhs (.closure dstRt ⟨target, val, aliasCaptures dstAliases⟩))
    (hValid : (if avoiding.isNone || covariant then .yield (some val) else
      withResult (CompilerTyp.memberBounds ⟨target, val, targetCaptures⟩ context context fuel) (some val)
        (λ (lower, upper) => (lower.subtype upper context fuel).map
          (λ accepted => some (if accepted then val else .TBot)))) = .yield (some res)) :
    directed dir targetCtx lhs (.closure dstRt ⟨target, res, aliasCaptures dstAliases⟩) := by
  rcases quoteValidateCases hValid with rfl | ⟨rfl, hAvSome, hCovFalse⟩
  · exact hVal
  · have hDirFalse : dir = false := by
      rcases hDir with hNone | hEq
      · simp [hNone] at hAvSome
      · rw [hEq, hCovFalse]
    subst hDirFalse
    exact .sub_bot _

/-- Every type produced by `quoteType` without runtime imports only references bound slots and is reflexive. -/
private theorem quoteTypeRefl (budget : Nat) :
    ∀ {self context targetCtx semNames semTarget target names targetCaptures dstAliases dstRt avoiding res}
      (_dst : quoteDstOk context targetCtx semNames semTarget target names targetCaptures dstAliases dstRt)
      (_quoted : quoteType self none context target names targetCaptures budget avoiding = .yield (some res)),
      Sub targetCtx (.closure dstRt ⟨target, res, aliasCaptures dstAliases⟩)
        (.closure dstRt ⟨target, res, aliasCaptures dstAliases⟩) := by
  induction budget using Nat.strongRecOn with
  | ind budget ihFuel =>
    cases budget with
    | zero =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ hQ
      unfold quoteType at hQ; cases hQ
    | succ k =>
      have hVisit : ∀ {srcN} (node : Typ srcN)
          {avoiding context targetCtx semNames semTarget target names targetCaptures dstAliases dstRt captured cov res}
          (_dst : quoteDstOk context targetCtx semNames semTarget target names targetCaptures dstAliases dstRt)
          (_quoted : quoteType.visit none avoiding k
            (λ s i c t nm tc => quoteType s i c t nm tc k)
            (λ {t} v c tc cov =>
              if avoiding.isNone || cov then .yield (some v) else
                withResult (CompilerTyp.memberBounds ⟨t, v, tc⟩ c c k) (some v) (λ (lo, hi) =>
                  (lo.subtype hi c k).map (λ acc => some (if acc then v else .TBot))))
            node (λ _ => .only) rfl captured context target names targetCaptures cov = .yield (some res)),
          Sub targetCtx (.closure dstRt ⟨target, res, aliasCaptures dstAliases⟩)
            (.closure dstRt ⟨target, res, aliasCaptures dstAliases⟩) := by
        intro srcN node
        induction hDepth : stripDepth node (λ _ => .only) using Nat.strongRecOn generalizing srcN with
        | ind depth ihNode =>
          intro avoiding context targetCtx semNames semTarget target names targetCaptures
            dstAliases dstRt captured cov res dst hQ
          match node with
          | .TTop => unfold quoteType.visit at hQ; cases Option.some.inj (Rec.Outcome.yield.inj hQ); exact .sub_top _
          | .TBot => unfold quoteType.visit at hQ; cases Option.some.inj (Rec.Outcome.yield.inj hQ); exact .sub_bot _
          | .TLit => unfold quoteType.visit at hQ; cases Option.some.inj (Rec.Outcome.yield.inj hQ); exact .sub_lit
          | .TAnd left right =>
            unfold quoteType.visit at hQ
            obtain ⟨lQ, hQL, hRest⟩ := andThenSome hQ
            obtain ⟨rQ, hQR, hValid⟩ := andThenSome hRest
            have hL := ihNode (stripDepth left (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega) left rfl dst hQL
            have hR := ihNode (stripDepth right (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega) right rfl dst hQR
            rcases quoteValidateCases hValid with rfl | ⟨rfl, _, _⟩
            · exact directedAndRt (up := true) hL hR
            · exact .sub_bot _
          | .TOr left right =>
            unfold quoteType.visit at hQ
            obtain ⟨lQ, hQL, hRest⟩ := andThenSome hQ
            obtain ⟨rQ, hQR, hEq⟩ := mapOptionSome hRest
            subst hEq
            have hL := ihNode (stripDepth left (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega) left rfl dst hQL
            have hR := ihNode (stripDepth right (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega) right rfl dst hQR
            exact directedOrRt (up := true) hL hR
          | .TOnlyMember lower upper =>
            unfold quoteType.visit at hQ
            obtain ⟨loQ, hQLo, hRest⟩ := andThenSome hQ
            obtain ⟨hiQ, hQHi, hValid⟩ := andThenSome hRest
            have hLo := ihNode (stripDepth lower (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega) lower rfl dst hQLo
            have hHi := ihNode (stripDepth upper (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega) upper rfl dst hQHi
            rcases quoteValidateCases hValid with rfl | ⟨rfl, _, _⟩
            · exact .sub_mem (left := ⟨dstRt, ⟨target, loQ, aliasCaptures dstAliases⟩, hiQ⟩)
                (right := ⟨dstRt, ⟨target, loQ, aliasCaptures dstAliases⟩, hiQ⟩) hLo hHi
            · exact .sub_bot _
          | .TFn input (.mk body) =>
            have hDepthEq : depth = max (stripDepth input (λ _ => .only)) (stripDepth (body .only) (λ _ => .only)) + 1 :=
              hDepth.symm
            unfold quoteType.visit at hQ
            obtain ⟨inQ, hQIn, hRest⟩ := andThenSome hQ
            obtain ⟨outQ, hQOut, hEq⟩ := mapOptionSome hRest
            subst hEq
            have hIn := ihNode (stripDepth input (λ _ => .only)) (by omega) input rfl dst hQIn
            let fresh := CompilerTyp.freshIndex srcN captured context (max target (CompilerTyp.bindingIndex targetCaptures))
            have hFreshCtx : CompilerTyp.bindingIndex context < fresh := by dsimp only [fresh, CompilerTyp.freshIndex]; omega
            have hFreshTarget : max target (CompilerTyp.bindingIndex targetCaptures) < fresh := by
              dsimp only [fresh, CompilerTyp.freshIndex]; omega
            let rFn : FunctionType := ⟨dstRt, ⟨target, inQ, aliasCaptures dstAliases⟩, .mk (λ _ => outQ)⟩
            refine .sub_all (left := rFn) (right := rFn) (bindingKeys targetCtx ++ bindingKeys dstRt) hIn
              (λ freshSem hAvail hDstFresh _ => ?_)
            have hAbsent : targetCtx freshSem = none := bindingKeysNone (λ h => hAvail (List.mem_append_left _ h))
            have dst' := quoteDstOkExtend dst inQ hFreshCtx hFreshTarget hAbsent hDstFresh (quoteDstTargetApprox dst inQ)
            exact ihNode (stripDepth (body .only) (λ _ => .only)) (by omega) (body .only) rfl dst' hQOut
          | .TOnlySelection owner =>
            cases owner with
            | val value =>
              cases value with
              | onlyTypeDef inner =>
                unfold quoteType.visit at hQ
                exact ihNode (stripDepth inner (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega) inner rfl dst hQ
              | lit _
              | fn _ _
              | fnPrimitive _ _ =>
                unfold quoteType.visit at hQ; cases hQ
            | ref carrier under =>
              unfold quoteType.visit at hQ
              dsimp only at hQ
              cases hCap : captured.get under.sourceIndex.down with
              | some entry =>
                rw [hCap] at hQ
                dsimp only at hQ
                have hQB : ∀ (iv : CompilerTyp.MemberInterval)
                    (_h : (if (avoiding == some under.sourceIndex.down) = true then
                        quoteType (if cov = true then iv.2 else iv.1) none context target names targetCaptures k
                      else
                        (CompilerTyp.combine false (iv.1.subtype iv.2 context k) (λ _ => iv.2.subtype iv.1 context k)).flatMap
                          (λ acc => if acc = true then quoteType iv.2 none context target names targetCaptures k
                            else .yield none)) = .yield (some res)),
                    Sub targetCtx (.closure dstRt ⟨target, res, aliasCaptures dstAliases⟩)
                      (.closure dstRt ⟨target, res, aliasCaptures dstAliases⟩) := by
                  intro iv h
                  by_cases hAv : (avoiding == some under.sourceIndex.down) = true
                  · simp only [hAv, ↓reduceIte] at h
                    exact ihFuel k (Nat.lt_succ_self k) dst h
                  · simp only [hAv, Bool.false_eq_true, ↓reduceIte] at h
                    cases hC : CompilerTyp.combine false (iv.1.subtype iv.2 context k) (λ _ => iv.2.subtype iv.1 context k) with
                    | outOfFuel => rw [hC] at h; cases h
                    | yield acc =>
                      rw [hC] at h
                      cases acc with
                      | false => cases h
                      | true => exact ihFuel k (Nat.lt_succ_self k) dst h
                cases hDM : (if (avoiding == some under.sourceIndex.down) = true then none else CompilerTyp.declaredMember entry) with
                | some iv => rw [hDM] at hQ; exact hQB iv hQ
                | none =>
                  rw [hDM] at hQ
                  obtain ⟨iv, _, hUse⟩ := andThenSome hQ
                  exact hQB iv hUse
              | none =>
                rw [hCap] at hQ
                dsimp only at hQ
                cases hCtx : context.get under.sourceIndex.down with
                | none => rw [hCtx] at hQ; dsimp only at hQ; cases hQ
                | some ctxEntry =>
                  rw [hCtx] at hQ
                  dsimp only at hQ
                  obtain ⟨_, _, hFromDst⟩ := quoteDstRef dst hCtx (quoteRefSelection hQ)
                  exact .sub_trans hFromDst.1 hFromDst.2
      intro self context targetCtx semNames semTarget target names targetCaptures
        dstAliases dstRt avoiding res dst hQ
      rcases self with ⟨sN, sVal, sCap⟩
      unfold quoteType at hQ
      exact hVisit sVal dst hQ

/-- Soundness of `quoteType` when `imports = none` (for both `avoiding = none` and `avoiding = some _`). -/
private theorem quoteTypeNoneSound (budget : Nat) :
    ∀ {context targetCtx semNames semTarget target names targetCaptures dstAliases dstRt}
      {srcScope srcN captured avoiding node res}
      (_dst : quoteDstOk context targetCtx semNames semTarget target names targetCaptures dstAliases dstRt)
      (_src : quoteSrcOk context targetCtx semNames semTarget srcScope srcN captured avoiding)
      (_quoted : quoteType ⟨srcN, node, captured⟩ none context target names targetCaptures budget avoiding =
        .yield (some res))
      (dir : Bool) (_hDir : avoiding = none ∨ dir = true),
      directed dir targetCtx (stripped srcScope dir ⟨srcN, node, captured⟩)
        (.closure dstRt ⟨target, res, aliasCaptures dstAliases⟩) := by
  induction budget using Nat.strongRecOn with
  | ind budget ihFuel =>
    cases budget with
    | zero =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ
      unfold quoteType at hQ
      cases hQ
    | succ k =>
      have hVisit : ∀ {srcN} (node : Typ srcN)
          {context targetCtx semNames semTarget target names targetCaptures dstAliases dstRt}
          {srcScope captured avoiding covariant res}
          (_dst : quoteDstOk context targetCtx semNames semTarget target names targetCaptures dstAliases dstRt)
          (_src : quoteSrcOk context targetCtx semNames semTarget srcScope srcN captured avoiding)
          (_quoted : quoteType.visit none avoiding k
            (λ s i c t nm tc => quoteType s i c t nm tc k)
            (λ {t} v c tc cov =>
              if avoiding.isNone || cov then .yield (some v) else
                withResult (CompilerTyp.memberBounds ⟨t, v, tc⟩ c c k) (some v) (λ (lo, hi) =>
                  (lo.subtype hi c k).map (λ acc => some (if acc then v else .TBot))))
            node (λ _ => .only) rfl captured context target names targetCaptures covariant = .yield (some res))
          (dir : Bool) (_hDir : avoiding = none ∨ dir = covariant),
          directed dir targetCtx (stripped srcScope dir ⟨srcN, node, captured⟩)
            (.closure dstRt ⟨target, res, aliasCaptures dstAliases⟩) := by
        intro srcN node
        induction hDepth : stripDepth node (λ _ => .only) using Nat.strongRecOn generalizing srcN with
        | ind depth ihNode =>
          intro context targetCtx semNames semTarget target names targetCaptures dstAliases dstRt
            srcScope captured avoiding covariant res dst src hQ dir hDir
          match node with
          | .TTop =>
            unfold quoteType.visit at hQ
            cases Option.some.inj (Rec.Outcome.yield.inj hQ)
            simp only [stripped, stripTyp]
            cases dir <;> exact .sub_top _
          | .TBot =>
            unfold quoteType.visit at hQ
            cases Option.some.inj (Rec.Outcome.yield.inj hQ)
            simp only [stripped, stripTyp]
            cases dir <;> exact .sub_bot _
          | .TLit =>
            unfold quoteType.visit at hQ
            cases Option.some.inj (Rec.Outcome.yield.inj hQ)
            simp only [stripped, stripTyp]
            cases dir <;> exact .sub_lit
          | .TAnd left right =>
            unfold quoteType.visit at hQ
            obtain ⟨lQ, hQL, hRest⟩ := andThenSome hQ
            obtain ⟨rQ, hQR, hValid⟩ := andThenSome hRest
            have hL := ihNode (stripDepth left (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega)
              left rfl dst src hQL dir hDir
            have hR := ihNode (stripDepth right (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega)
              right rfl dst src hQR dir hDir
            have hAnd : directed dir targetCtx (stripped srcScope dir ⟨srcN, .TAnd left right, captured⟩)
                (.closure dstRt ⟨target, .TAnd lQ rQ, aliasCaptures dstAliases⟩) := by
              simpa only [stripped, stripTyp] using directedAndRt hL hR
            exact quoteValidateSound hDir hAnd hValid
          | .TOr left right =>
            unfold quoteType.visit at hQ
            obtain ⟨lQ, hQL, hRest⟩ := andThenSome hQ
            obtain ⟨rQ, hQR, hEq⟩ := mapOptionSome hRest
            subst hEq
            have hL := ihNode (stripDepth left (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega)
              left rfl dst src hQL dir hDir
            have hR := ihNode (stripDepth right (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega)
              right rfl dst src hQR dir hDir
            simpa only [stripped, stripTyp] using directedOrRt hL hR
          | .TOnlyMember lower upper =>
            unfold quoteType.visit at hQ
            obtain ⟨loQ, hQLo, hRest⟩ := andThenSome hQ
            obtain ⟨hiQ, hQHi, hValid⟩ := andThenSome hRest
            have hDirFlip : avoiding = none ∨ (!dir) = (!covariant) := by
              rcases hDir with hN | hE
              · exact .inl hN
              · exact .inr (congrArg (!·) hE)
            have hLo := ihNode (stripDepth lower (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega)
              lower rfl dst src hQLo (!dir) hDirFlip
            have hHi := ihNode (stripDepth upper (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega)
              upper rfl dst src hQHi dir hDir
            let l : MemberType := ⟨.empty, ⟨srcScope.target, stripTyp (!dir) srcScope.names srcScope.target srcScope.locals
              ⟨srcN, lower, captured⟩, aliasCaptures srcScope.aliases⟩,
              stripTyp dir srcScope.names srcScope.target srcScope.locals ⟨srcN, upper, captured⟩⟩
            let r : MemberType := ⟨dstRt, ⟨target, loQ, aliasCaptures dstAliases⟩, hiQ⟩
            have hMem : directed dir targetCtx (stripped srcScope dir ⟨srcN, .TOnlyMember lower upper, captured⟩)
                (.closure dstRt ⟨target, .TOnlyMember loQ hiQ, aliasCaptures dstAliases⟩) := by
              simpa only [stripped, stripTyp, l, r, MemberType.asType] using directedMember (left := l) (right := r) hLo hHi
            exact quoteValidateSound hDir hMem hValid
          | .TFn input (.mk body) =>
            have hDepthEq : depth = max (stripDepth input (λ _ => .only)) (stripDepth (body .only) (λ _ => .only)) + 1 :=
              hDepth.symm
            unfold quoteType.visit at hQ
            obtain ⟨inQ, hQIn, hRest⟩ := andThenSome hQ
            obtain ⟨outQ, hQOut, hEq⟩ := mapOptionSome hRest
            subst hEq
            have hDirFlip : avoiding = none ∨ (!dir) = (!covariant) := by
              rcases hDir with hN | hE
              · exact .inl hN
              · exact .inr (congrArg (!·) hE)
            have hIn := ihNode (stripDepth input (λ _ => .only)) (by omega) input rfl dst src hQIn (!dir) hDirFlip
            let fresh := CompilerTyp.freshIndex srcN captured context (max target (CompilerTyp.bindingIndex targetCaptures))
            have hFreshSrc : srcN < fresh := by dsimp only [fresh, CompilerTyp.freshIndex]; omega
            have hFreshCap : CompilerTyp.bindingIndex captured < fresh := by dsimp only [fresh, CompilerTyp.freshIndex]; omega
            have hFreshCtx : CompilerTyp.bindingIndex context < fresh := by dsimp only [fresh, CompilerTyp.freshIndex]; omega
            have hFreshTarget : max target (CompilerTyp.bindingIndex targetCaptures) < fresh := by
              dsimp only [fresh, CompilerTyp.freshIndex]; omega
            rw [strippedFn]
            let lFn := stripFunction srcScope dir ⟨srcN, input, captured⟩ (body .only)
            let rFn : FunctionType := ⟨dstRt, ⟨target, inQ, aliasCaptures dstAliases⟩, .mk (λ _ => outQ)⟩
            apply directedFunctionEx (left := lFn) (right := rFn) (bindingKeys targetCtx ++ bindingKeys dstRt) hIn
            intro freshSem hAvail _ hDstFresh
            have hNotCtx : freshSem ∉ bindingKeys targetCtx := λ h => hAvail (List.mem_append_left _ h)
            have hAbsent : targetCtx freshSem = none := bindingKeysNone hNotCtx
            have hSemInSub : Sub targetCtx (if dir then rFn.inputType else lFn.inputType)
                (stripped (ambientScope semNames semTarget) true ⟨target, inQ, targetCaptures⟩) := by
              cases dir
              · exact .sub_trans hIn (quoteDstTargetApprox dst inQ)
              · exact quoteDstTargetApprox dst inQ
            have dst' := quoteDstOkExtend dst inQ hFreshCtx hFreshTarget hAbsent hDstFresh hSemInSub
            have src' := quoteSrcOkExtend dst.ok src hFreshSrc hFreshCap hAbsent
              (inputTyp := ⟨target, inQ, targetCaptures⟩) (semIn := if dir then rFn.inputType else lFn.inputType)
            have hBody := ihNode (stripDepth (body .only) (λ _ => .only)) (by omega) (body .only) rfl dst' src' hQOut dir hDir
            have hEqLeft : stripped (srcScope.under (srcN + 1) freshSem) dir
                ⟨srcN + 1, body .only, captured.set (srcN + 1) (CompilerTyp.memberAlias fresh)⟩ =
                lFn.openOutput freshSem := by
              dsimp only [stripped, StripScope.under, lFn, stripFunction, FunctionType.openOutput,
                CompilerTyp.instantiate, aliasCaptures]
              rw [stripTypSetLocal (body .only) captured ⟨srcScope.target + 1, by simp [withSlot]⟩]
              rfl
            rw [hEqLeft] at hBody
            exact hBody
          | .TOnlySelection owner =>
            cases owner with
            | val value =>
              cases value with
              | onlyTypeDef inner =>
                unfold quoteType.visit at hQ
                simpa only [stripped, stripTyp] using
                  ihNode (stripDepth inner (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega)
                    inner rfl dst src hQ dir hDir
              | lit _
              | fn _ _
              | fnPrimitive _ _ =>
                unfold quoteType.visit at hQ; cases hQ
            | ref carrier under =>
              unfold quoteType.visit at hQ
              dsimp only at hQ
              have hLocal := src.localMatches under.sourceIndex.down
              cases hCap : captured.get under.sourceIndex.down with
              | none =>
                rw [hCap] at hQ hLocal
                cases hCtx : context.get under.sourceIndex.down with
                | none => rw [hCtx] at hQ; cases hQ
                | some ctxEntry =>
                  rw [hCtx] at hQ
                  obtain ⟨semSlot, hSemN, hFromDst⟩ := quoteDstRef dst hCtx (quoteRefSelection hQ)
                  obtain ⟨srcSlot, hSrcN, hSrcFit, hSrcAl, hSemN'⟩ :=
                    src.freeMatches _ (underIndexLe under rfl) ctxEntry hCtx hCap
                  cases Option.some.inj (hSemN.symm.trans hSemN')
                  obtain ⟨srcUnder, srcRefFound, srcSlotEq⟩ := referenceFound hSrcFit
                  obtain ⟨_, sem, hN'', _, hSemCtx, _⟩ := dst.ok.named _ ctxEntry hCtx
                  cases Option.some.inj (hSemN.symm.trans hN'')
                  have hFromSrc := referenceAlias (source := SerialParams semSlot) (carrier := .only) srcSlotEq
                    (aliasCapturesGet srcScope.aliases semSlot) (by simp [hSrcAl]) ⟨sem, hSemCtx⟩
                  dsimp only [stripped]
                  rw [stripTyp]
                  simp only [hLocal]
                  rw [hCap, hSrcN, stripRefFound srcRefFound]
                  cases dir
                  · exact .sub_trans hFromDst.1 hFromSrc.2
                  · exact .sub_trans hFromSrc.1 hFromDst.2
              | some entry =>
                rw [hCap] at hQ hLocal
                by_cases isAv : avoiding = some under.sourceIndex.down
                · have hAvBeq : (avoiding == some under.sourceIndex.down) = true := by rw [isAv, beq_self_eq_true]
                  simp only [isAv, ↓reduceIte] at hLocal
                  simp only [hAvBeq, ↓reduceIte] at hQ
                  obtain ⟨eEx, localSlot, argSem, hLoc, hLocFit, hLocAl, hArgCtx, hArgSub⟩ := hLocal
                  obtain ⟨⟨lo, hi⟩, hMb, hFollow⟩ := andThenSome hQ
                  obtain ⟨hMemSub, loEx, hiEx, _⟩ :=
                    (subtypeWithSound k).memberBounds dst.ok eEx (allKeysInCtxSelf context) hMb
                  obtain ⟨locUnder, locRefFound, locSlotEq⟩ := referenceFound hLocFit
                  have hFromLoc := referenceAlias (source := SerialParams localSlot) (carrier := .only) locSlotEq
                    (aliasCapturesGet srcScope.aliases localSlot) (by simp [hLocAl]) ⟨.closure .empty entry, hArgCtx⟩
                  have hasMem : Has targetCtx
                      ⟨.empty, argSem, .ref (P' := SerialParams argSem) .only .same, .empty⟩
                      (MemberType.asType ⟨.empty,
                        ⟨semTarget, stripTyp false semNames semTarget (λ _ => none) lo, .empty⟩,
                        stripTyp true semNames semTarget (λ _ => none) hi⟩) :=
                    .has_sub (.has_var rfl rfl rfl hArgCtx) (.sub_trans hArgSub hMemSub)
                  have hDirEq : dir = covariant := by
                    rcases hDir with hNone | hEq
                    · rw [hNone] at isAv; cases isAv
                    · exact hEq
                  subst hDirEq
                  dsimp only [stripped]
                  rw [stripTyp]
                  simp only [hLoc, stripRefFound locRefFound]
                  cases dir with
                  | true =>
                    simp only [↓reduceIte] at hFollow
                    rcases hi with ⟨hiN, hiVal, hiCap⟩
                    have hFollowSub := ihFuel k (Nat.lt_succ_self k) dst (quoteSrcOkExact dst.ok hiEx) hFollow true (.inl rfl)
                    exact .sub_trans hFromLoc.1 (.sub_trans (.sub_sel1 hasMem) hFollowSub)
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hFollow
                    rcases lo with ⟨loN, loVal, loCap⟩
                    have hFollowSub := ihFuel k (Nat.lt_succ_self k) dst (quoteSrcOkExact dst.ok loEx) hFollow false (.inl rfl)
                    exact .sub_trans hFollowSub (.sub_trans (.sub_sel2 hasMem) hFromLoc.2)
                · have hAvBeq : (avoiding == some under.sourceIndex.down) = false := beq_false_of_ne isAv
                  simp only [isAv, ↓reduceIte] at hLocal
                  simp only [hAvBeq, Bool.false_eq_true, ↓reduceIte] at hQ
                  obtain ⟨sc, body, cap, hEq, hCapEx, hLocCase⟩ := hLocal
                  subst hEq
                  dsimp only [CompilerTyp.declaredMember] at hQ
                  cases hEx : CompilerTyp.combine false (CompilerTyp.subtype ⟨sc, body, cap⟩ ⟨sc, body, cap⟩ context k)
                      (λ _ => CompilerTyp.subtype ⟨sc, body, cap⟩ ⟨sc, body, cap⟩ context k) with
                  | outOfFuel => rw [hEx] at hQ; cases hQ
                  | yield acc =>
                    rw [hEx] at hQ
                    cases acc with
                    | false => cases hQ
                    | true =>
                      have hFollowSub := ihFuel k (Nat.lt_succ_self k) dst (quoteSrcOkExact dst.ok hCapEx) hQ dir (.inl rfl)
                      cases hLoc : srcScope.locals under.sourceIndex.down with
                      | none =>
                        rw [hLoc] at hLocCase
                        dsimp only [stripped]
                        rw [stripTyp]
                        simp only [hLoc]
                        rw [hCap]
                        dsimp only
                        have hBelow := uncapturedOkBelow (fresh := CompilerTyp.scopeIndex ⟨sc, .TOnlyMember body body, cap⟩ + 1)
                          (self := ⟨sc, body, cap⟩) (by
                            rw [CompilerTyp.scopeIndex, CompilerTyp.scopeIndex]
                            omega)
                        have hAgree : stripAgreement targetCtx { srcScope with locals := λ _ => none }
                            (ambientScope semNames semTarget) sc cap
                            (λ key => key < CompilerTyp.scopeIndex ⟨sc, .TOnlyMember body body, cap⟩ + 1) :=
                          ⟨λ _ => .absent, λ key fit => hLocCase key (by omega),
                            λ key inS _ => by
                              unfold uncapturedOk at hBelow
                              exact hBelow.1 key inS,
                            by
                              unfold uncapturedOk at hBelow
                              exact hBelow.2⟩
                        cases dir
                        · exact .sub_trans hFollowSub (stripSub body cap hAgree false false)
                        · exact .sub_trans (stripSub body cap hAgree true false) hFollowSub
                      | some localSlot =>
                        rw [hLoc] at hLocCase
                        obtain ⟨hLocFit, cKey, semSlot, hAlEq, hSemN, hLocId⟩ := hLocCase
                        cases hAlEq
                        obtain ⟨cE, hC⟩ := dst.ok.onlyBound cKey semSlot hSemN
                        obtain ⟨semSlot', sem, hSemN', _, hSemCtx, _⟩ := dst.ok.named cKey cE hC
                        cases Option.some.inj (hSemN.symm.trans hSemN')
                        obtain ⟨locUnder, locRefFound, locSlotEq⟩ := referenceFound hLocFit
                        have hFromLoc := referenceAlias (source := SerialParams localSlot) (carrier := .only) locSlotEq
                          (aliasCapturesGet srcScope.aliases localSlot)
                          (by
                            cases hA : srcScope.aliases localSlot <;> simp [hA] at hLocId ⊢ <;> exact hLocId)
                          ⟨sem, hSemCtx⟩
                        have hFromAmb := strippedMemberAlias (dir := dir) dst.ok hSemN
                        dsimp only [stripped]
                        rw [stripTyp]
                        simp only [hLoc, stripRefFound locRefFound]
                        cases dir
                        · exact .sub_trans hFollowSub (.sub_trans hFromAmb.1 hFromLoc.2)
                        · exact .sub_trans (.sub_trans hFromLoc.1 hFromAmb.2) hFollowSub
      intro context targetCtx semNames semTarget target names targetCaptures dstAliases dstRt
        srcScope srcN captured avoiding node res dst src hQ dir hDir
      unfold quoteType at hQ
      exact hVisit node dst src hQ dir hDir

/-- Monotonicity of `typScoped` in the allowed-index predicate. -/
private theorem typScopedMono {active₁ active₂} {node : Typ n}
    (weaken : ∀ (index : Nat) (_allowed : active₁ index), active₂ index)
    (inScope : typScoped active₁ node) :
    typScoped active₂ node := by
  induction inScope generalizing active₂ with
  | top => exact .top
  | bot => exact .bot
  | lit => exact .lit
  | and _ _ ihL ihR => exact .and (ihL weaken) (ihR weaken)
  | or _ _ ihL ihR => exact .or (ihL weaken) (ihR weaken)
  | member _ _ ihLo ihHi => exact .member (ihLo weaken) (ihHi weaken)
  | fn _ _ ihIn ihOut => exact .fn (ihIn weaken) (ihOut (λ idx h => h.imp id (weaken idx)))
  | selDef _ ih => exact .selDef (ih weaken)
  | selRef allowed => exact .selRef (weaken _ allowed)

/-- `reference target index` succeeds only when `index ≤ target`. -/
private theorem referenceLe {target index found} (hit : reference target index = some found) :
    index ≤ target := by
  induction target with
  | zero =>
    unfold reference at hit
    by_cases hEq : index = 0
    · omega
    · simp [hEq] at hit
  | succ target ih =>
    unfold reference at hit
    by_cases hEq : index = target + 1
    · omega
    · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte] at hit
      cases hPrev : reference target index with
      | none => rw [hPrev] at hit; cases hit
      | some _ => exact Nat.le_succ_of_le (ih hPrev)

/-- Every input type accepted by `quoteType` with runtime imports only selects captured or imported slots. -/
private theorem quoteTypeInputScoped {srcN impRt captured context target names targetCaptures budget avoiding res node active}
    (hAct : ∀ (index : Nat) (_inScope : index ≤ srcN)
      (_bound : captured index ≠ none ∨ impRt index ≠ none), active index)
    (quoted : quoteType ⟨srcN, node, captured⟩ (some impRt) context target names targetCaptures budget avoiding =
      .yield (some res)) :
    typScoped active node := by
  cases budget with
  | zero => unfold quoteType at quoted; cases quoted
  | succ k =>
    unfold quoteType at quoted
    have hVisit : ∀ {sN} (nd : Typ sN) {cap c t nm tc cov r act}
        (_hA : ∀ (index : Nat) (_inS : index ≤ sN) (_b : cap index ≠ none ∨ impRt index ≠ none), act index)
        (_hQ : quoteType.visit (some impRt) avoiding k (λ s i c t nm tc => quoteType s i c t nm tc k)
          (λ {t} v c tc cov =>
            if avoiding.isNone || cov then .yield (some v) else
              withResult (CompilerTyp.memberBounds ⟨t, v, tc⟩ c c k) (some v) (λ (lo, hi) =>
                (lo.subtype hi c k).map (λ acc => some (if acc then v else .TBot))))
          nd (λ _ => .only) rfl cap c t nm tc cov = .yield (some r)),
        typScoped act nd := by
      intro sN nd
      induction hDepth : stripDepth nd (λ _ => .only) using Nat.strongRecOn generalizing sN with
      | ind depth ih =>
        intro cap c t nm tc cov r act hA hQ
        match nd with
        | .TTop => exact .top
        | .TBot => exact .bot
        | .TLit => exact .lit
        | .TAnd left right =>
          unfold quoteType.visit at hQ
          obtain ⟨_, hQL, hRest⟩ := andThenSome hQ
          obtain ⟨_, hQR, _⟩ := andThenSome hRest
          exact .and (ih (stripDepth left (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega) left rfl hA hQL)
            (ih (stripDepth right (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega) right rfl hA hQR)
        | .TOr left right =>
          unfold quoteType.visit at hQ
          obtain ⟨_, hQL, hRest⟩ := andThenSome hQ
          obtain ⟨_, hQR, _⟩ := mapOptionSome hRest
          exact .or (ih (stripDepth left (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega) left rfl hA hQL)
            (ih (stripDepth right (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega) right rfl hA hQR)
        | .TOnlyMember lower upper =>
          unfold quoteType.visit at hQ
          obtain ⟨_, hQLo, hRest⟩ := andThenSome hQ
          obtain ⟨_, hQHi, _⟩ := andThenSome hRest
          exact .member (ih (stripDepth lower (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega) lower rfl hA hQLo)
            (ih (stripDepth upper (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega) upper rfl hA hQHi)
        | .TFn input (.mk body) =>
          have hDepthEq : depth = max (stripDepth input (λ _ => .only)) (stripDepth (body .only) (λ _ => .only)) + 1 :=
            hDepth.symm
          unfold quoteType.visit at hQ
          obtain ⟨_, hQIn, hRest⟩ := andThenSome hQ
          obtain ⟨_, hQOut, _⟩ := mapOptionSome hRest
          refine .fn (ih (stripDepth input (λ _ => .only)) (by omega) input rfl hA hQIn) ?_
          refine ih (stripDepth (body .only) (λ _ => .only)) (by omega) (body .only) rfl ?_ hQOut
          intro idx inS hB
          dsimp only at inS
          by_cases same : idx = sN + 1
          · exact .inl same
          · refine .inr (hA idx (by omega) ?_)
            rcases hB with hC | hI
            · left; simpa only [NatBindings.get, ite_eq_right (Ne.symm same)] using hC
            · exact .inr hI
        | .TOnlySelection owner =>
          cases owner with
          | val value =>
            cases value with
            | onlyTypeDef inner =>
              unfold quoteType.visit at hQ
              exact .selDef (ih (stripDepth inner (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega) inner rfl hA hQ)
            | lit _
            | fn _ _
            | fnPrimitive _ _ =>
              unfold quoteType.visit at hQ; cases hQ
          | ref carrier under =>
            unfold quoteType.visit at hQ
            dsimp only at hQ
            cases hC : cap.get under.sourceIndex.down with
            | some _ => exact .selRef (hA _ (underIndexLe under rfl) (.inl (by simp [hC])))
            | none =>
              rw [hC] at hQ
              cases hI : impRt.get under.sourceIndex.down with
              | none => rw [hI] at hQ; cases hQ
              | some _ => exact .selRef (hA _ (underIndexLe under rfl) (.inr (by simp [hI])))
    exact hVisit node hAct quoted

/-- Every output type produced by `quoteType` only selects renamed contextual slots. -/
private theorem quoteTypeOutputScoped (budget : Nat) :
    ∀ {self imports context target names targetCaptures avoiding res active}
      (_hAct : ∀ (index : Nat) (entry : CompilerTyp) (_found : context index = some entry), active (names index))
      (_quoted : quoteType self imports context target names targetCaptures budget avoiding = .yield (some res)),
      typScoped active res := by
  induction budget using Nat.strongRecOn with
  | ind budget ihFuel =>
    cases budget with
    | zero =>
      intro _ _ _ _ _ _ _ _ _ _ hQ
      unfold quoteType at hQ; cases hQ
    | succ k =>
      have hVisit : ∀ {srcN} (node : Typ srcN)
          {imports avoiding context target names targetCaptures captured cov res active}
          (_hAct : ∀ (index : Nat) (entry : CompilerTyp) (_found : context index = some entry), active (names index))
          (_hQ : quoteType.visit imports avoiding k (λ s i c t nm tc => quoteType s i c t nm tc k)
            (λ {t} v c tc cov =>
              if avoiding.isNone || cov then .yield (some v) else
                withResult (CompilerTyp.memberBounds ⟨t, v, tc⟩ c c k) (some v) (λ (lo, hi) =>
                  (lo.subtype hi c k).map (λ acc => some (if acc then v else .TBot))))
            node (λ _ => .only) rfl captured context target names targetCaptures cov = .yield (some res)),
          typScoped active res := by
        intro srcN node
        induction hDepth : stripDepth node (λ _ => .only) using Nat.strongRecOn generalizing srcN with
        | ind depth ihNode =>
          intro imports avoiding context target names targetCaptures captured cov res active hAct hQ
          match node with
          | .TTop => unfold quoteType.visit at hQ; cases Option.some.inj (Rec.Outcome.yield.inj hQ); exact .top
          | .TBot => unfold quoteType.visit at hQ; cases Option.some.inj (Rec.Outcome.yield.inj hQ); exact .bot
          | .TLit => unfold quoteType.visit at hQ; cases Option.some.inj (Rec.Outcome.yield.inj hQ); exact .lit
          | .TAnd left right =>
            unfold quoteType.visit at hQ
            obtain ⟨lQ, hQL, hRest⟩ := andThenSome hQ
            obtain ⟨rQ, hQR, hValid⟩ := andThenSome hRest
            rcases quoteValidateCases hValid with rfl | ⟨rfl, _, _⟩
            · exact .and (ihNode (stripDepth left (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega) left rfl hAct hQL)
                (ihNode (stripDepth right (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega) right rfl hAct hQR)
            · exact .bot
          | .TOr left right =>
            unfold quoteType.visit at hQ
            obtain ⟨lQ, hQL, hRest⟩ := andThenSome hQ
            obtain ⟨rQ, hQR, rfl⟩ := mapOptionSome hRest
            exact .or (ihNode (stripDepth left (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega) left rfl hAct hQL)
              (ihNode (stripDepth right (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega) right rfl hAct hQR)
          | .TOnlyMember lower upper =>
            unfold quoteType.visit at hQ
            obtain ⟨loQ, hQLo, hRest⟩ := andThenSome hQ
            obtain ⟨hiQ, hQHi, hValid⟩ := andThenSome hRest
            rcases quoteValidateCases hValid with rfl | ⟨rfl, _, _⟩
            · exact .member (ihNode (stripDepth lower (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega) lower rfl hAct hQLo)
                (ihNode (stripDepth upper (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega) upper rfl hAct hQHi)
            · exact .bot
          | .TFn input (.mk body) =>
            have hDepthEq : depth = max (stripDepth input (λ _ => .only)) (stripDepth (body .only) (λ _ => .only)) + 1 :=
              hDepth.symm
            unfold quoteType.visit at hQ
            obtain ⟨inQ, hQIn, hRest⟩ := andThenSome hQ
            obtain ⟨outQ, hQOut, rfl⟩ := mapOptionSome hRest
            refine .fn (ihNode (stripDepth input (λ _ => .only)) (by omega) input rfl hAct hQIn) ?_
            refine ihNode (stripDepth (body .only) (λ _ => .only)) (by omega) (body .only) rfl ?_ hQOut
            intro idx entry found
            let fresh := CompilerTyp.freshIndex srcN captured context (max target (CompilerTyp.bindingIndex targetCaptures))
            by_cases same : idx = fresh
            · subst idx
              simp only [fresh, beq_self_eq_true, ↓reduceIte]
              exact .inl trivial
            · simp only [fresh, beq_false_of_ne same, Bool.false_eq_true, ↓reduceIte]
              have hOld : context idx = some entry := by simpa only [fresh, NatBindings.get, ite_eq_right (Ne.symm same)] using found
              exact .inr (hAct idx entry hOld)
          | .TOnlySelection owner =>
            cases owner with
            | val value =>
              cases value with
              | onlyTypeDef inner =>
                unfold quoteType.visit at hQ
                exact ihNode (stripDepth inner (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega) inner rfl hAct hQ
              | lit _
              | fn _ _
              | fnPrimitive _ _ =>
                unfold quoteType.visit at hQ; cases hQ
            | ref carrier under =>
              unfold quoteType.visit at hQ
              dsimp only at hQ
              cases hCap : captured.get under.sourceIndex.down with
              | some entry =>
                rw [hCap] at hQ
                dsimp only at hQ
                have hQB : ∀ (iv : CompilerTyp.MemberInterval)
                    (_h : (if (avoiding == some under.sourceIndex.down) = true then
                        quoteType (if cov = true then iv.2 else iv.1) none context target names targetCaptures k
                      else
                        (CompilerTyp.combine false (iv.1.subtype iv.2 context k) (λ _ => iv.2.subtype iv.1 context k)).flatMap
                          (λ acc => if acc = true then quoteType iv.2 none context target names targetCaptures k
                            else .yield none)) = .yield (some res)),
                    typScoped active res := by
                  intro iv h
                  by_cases hAv : (avoiding == some under.sourceIndex.down) = true
                  · simp only [hAv, ↓reduceIte] at h
                    exact ihFuel k (Nat.lt_succ_self k) hAct h
                  · simp only [hAv, Bool.false_eq_true, ↓reduceIte] at h
                    cases hC : CompilerTyp.combine false (iv.1.subtype iv.2 context k) (λ _ => iv.2.subtype iv.1 context k) with
                    | outOfFuel => rw [hC] at h; cases h
                    | yield acc =>
                      rw [hC] at h
                      cases acc with
                      | false => cases h
                      | true => exact ihFuel k (Nat.lt_succ_self k) hAct h
                cases hDM : (if (avoiding == some under.sourceIndex.down) = true then none else CompilerTyp.declaredMember entry) with
                | some iv => rw [hDM] at hQ; exact hQB iv hQ
                | none =>
                  rw [hDM] at hQ
                  obtain ⟨iv, _, hUse⟩ := andThenSome hQ
                  exact hQB iv hUse
              | none =>
                rw [hCap] at hQ
                dsimp only at hQ
                cases imports with
                | some imp =>
                  dsimp only at hQ
                  cases hImp : imp.get under.sourceIndex.down with
                  | none => rw [hImp] at hQ; cases hQ
                  | some _ =>
                    rw [hImp] at hQ
                    exact ihFuel k (Nat.lt_succ_self k) hAct hQ
                | none =>
                  dsimp only at hQ
                  cases hCtx : context.get under.sourceIndex.down with
                  | none => rw [hCtx] at hQ; cases hQ
                  | some ctxEntry =>
                    rw [hCtx] at hQ
                    dsimp only at hQ
                    have hSel := quoteRefSelection hQ
                    cases hRef : reference target (names under.sourceIndex.down) with
                    | none => rw [hRef] at hSel; cases hSel
                    | some _ =>
                      obtain ⟨dstUnder, dstRefFound, dstSlot⟩ := referenceFound (referenceLe hRef)
                      rw [dstRefFound] at hSel
                      cases Option.some.inj hSel
                      exact .selRef (by rw [dstSlot]; exact hAct _ ctxEntry hCtx)
      intro self imports context target names targetCaptures avoiding res active hAct hQ
      rcases self with ⟨_, sVal, _⟩
      unfold quoteType at hQ
      exact hVisit sVal hAct hQ

/-- Source-side invariant for `quoteType.visit` when resolving runtime imports (`imports = some impRt`). -/
private structure quoteImpOk (semNames : SlotMap) (semRt impRt : ExeBindings) (srcN : Nat)
    (captured rawCap : NatBindings CompilerTyp) : Prop where
  capMatch : ∀ (index : Nat) (_inScope : index ≤ srcN),
    match captured index with
    | none => rawCap index = none ∧ semRt index = impRt index
    | some entry =>
      ∃ (cKey semSlot : Nat), entry = CompilerTyp.memberAlias cKey ∧
        semNames cKey = some semSlot ∧
        ∃ (rawAlias : Option Nat),
          rawCap index = rawAlias.map CompilerTyp.memberAlias ∧
          rawAlias.getD index = semSlot ∧
          semRt semSlot = none

/-- Soundness of `quoteType` when resolving runtime imports (`imports = some impRt`, `avoiding = none`). -/
private theorem quoteTypeImportsSound (budget : Nat) :
    ∀ {context targetCtx semNames semTarget target names targetCaptures dstAliases dstRt}
      {semRt impRt srcN captured rawCap node res}
      (_dst : quoteDstOk context targetCtx semNames semTarget target names targetCaptures dstAliases dstRt)
      (_imp : quoteImpOk semNames semRt impRt srcN captured rawCap)
      (_quoted : quoteType ⟨srcN, node, captured⟩ (some impRt) context target names targetCaptures budget none =
        .yield (some res))
      (dir : Bool),
      directed dir targetCtx (.closure semRt ⟨srcN, node, rawCap⟩)
        (.closure dstRt ⟨target, res, aliasCaptures dstAliases⟩) := by
  induction budget using Nat.strongRecOn with
  | ind budget ihFuel =>
    cases budget with
    | zero =>
      intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ
      unfold quoteType at hQ
      cases hQ
    | succ k =>
      have hVisit : ∀ {srcN} (node : Typ srcN)
          {context targetCtx semNames semTarget target names targetCaptures dstAliases dstRt}
          {semRt impRt captured rawCap covariant res}
          (_dst : quoteDstOk context targetCtx semNames semTarget target names targetCaptures dstAliases dstRt)
          (_imp : quoteImpOk semNames semRt impRt srcN captured rawCap)
          (_quoted : quoteType.visit (some impRt) none k
            (λ s i c t nm tc => quoteType s i c t nm tc k)
            (λ {t} v c tc cov =>
              if (none : Option Nat).isNone || cov then .yield (some v) else
                withResult (CompilerTyp.memberBounds ⟨t, v, tc⟩ c c k) (some v) (λ (lo, hi) =>
                  (lo.subtype hi c k).map (λ acc => some (if acc then v else .TBot))))
            node (λ _ => .only) rfl captured context target names targetCaptures covariant = .yield (some res))
          (dir : Bool),
          directed dir targetCtx (.closure semRt ⟨srcN, node, rawCap⟩)
            (.closure dstRt ⟨target, res, aliasCaptures dstAliases⟩) := by
        intro srcN node
        induction hDepth : stripDepth node (λ _ => .only) using Nat.strongRecOn generalizing srcN with
        | ind depth ihNode =>
          intro context targetCtx semNames semTarget target names targetCaptures dstAliases dstRt
            semRt impRt captured rawCap covariant res dst imp hQ dir
          match node with
          | .TTop =>
            unfold quoteType.visit at hQ
            cases Option.some.inj (Rec.Outcome.yield.inj hQ)
            cases dir <;> exact .sub_top _
          | .TBot =>
            unfold quoteType.visit at hQ
            cases Option.some.inj (Rec.Outcome.yield.inj hQ)
            cases dir <;> exact .sub_bot _
          | .TLit =>
            unfold quoteType.visit at hQ
            cases Option.some.inj (Rec.Outcome.yield.inj hQ)
            cases dir <;> exact .sub_lit
          | .TAnd left right =>
            unfold quoteType.visit at hQ
            obtain ⟨lQ, hQL, hRest⟩ := andThenSome hQ
            obtain ⟨rQ, hQR, hValid⟩ := andThenSome hRest
            cases Option.some.inj (Rec.Outcome.yield.inj hValid)
            have hL := ihNode (stripDepth left (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega)
              left rfl dst imp hQL dir
            have hR := ihNode (stripDepth right (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega)
              right rfl dst imp hQR dir
            exact directedAndRt hL hR
          | .TOr left right =>
            unfold quoteType.visit at hQ
            obtain ⟨lQ, hQL, hRest⟩ := andThenSome hQ
            obtain ⟨rQ, hQR, hEq⟩ := mapOptionSome hRest
            subst hEq
            have hL := ihNode (stripDepth left (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega)
              left rfl dst imp hQL dir
            have hR := ihNode (stripDepth right (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega)
              right rfl dst imp hQR dir
            exact directedOrRt hL hR
          | .TOnlyMember lower upper =>
            unfold quoteType.visit at hQ
            obtain ⟨loQ, hQLo, hRest⟩ := andThenSome hQ
            obtain ⟨hiQ, hQHi, hValid⟩ := andThenSome hRest
            cases Option.some.inj (Rec.Outcome.yield.inj hValid)
            have hLo := ihNode (stripDepth lower (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega)
              lower rfl dst imp hQLo (!dir)
            have hHi := ihNode (stripDepth upper (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega)
              upper rfl dst imp hQHi dir
            let l : MemberType := ⟨semRt, ⟨srcN, lower, rawCap⟩, upper⟩
            let r : MemberType := ⟨dstRt, ⟨target, loQ, aliasCaptures dstAliases⟩, hiQ⟩
            exact directedMember (left := l) (right := r) hLo hHi
          | .TFn input (.mk body) =>
            have hDepthEq : depth = max (stripDepth input (λ _ => .only)) (stripDepth (body .only) (λ _ => .only)) + 1 :=
              hDepth.symm
            unfold quoteType.visit at hQ
            obtain ⟨inQ, hQIn, hRest⟩ := andThenSome hQ
            obtain ⟨outQ, hQOut, hEq⟩ := mapOptionSome hRest
            subst hEq
            have hIn := ihNode (stripDepth input (λ _ => .only)) (by omega) input rfl dst imp hQIn (!dir)
            let fresh := CompilerTyp.freshIndex srcN captured context (max target (CompilerTyp.bindingIndex targetCaptures))
            have hFreshCap : CompilerTyp.bindingIndex captured < fresh := by dsimp only [fresh, CompilerTyp.freshIndex]; omega
            have hFreshCtx : CompilerTyp.bindingIndex context < fresh := by dsimp only [fresh, CompilerTyp.freshIndex]; omega
            have hFreshTarget : max target (CompilerTyp.bindingIndex targetCaptures) < fresh := by
              dsimp only [fresh, CompilerTyp.freshIndex]; omega
            let lFn : FunctionType := ⟨semRt, ⟨srcN, input, rawCap⟩, .mk body⟩
            let rFn : FunctionType := ⟨dstRt, ⟨target, inQ, aliasCaptures dstAliases⟩, .mk (λ _ => outQ)⟩
            apply directedFunctionEx (left := lFn) (right := rFn)
              (bindingKeys targetCtx ++ bindingKeys semRt ++ bindingKeys dstRt) hIn
            intro freshSem hAvail hSemFresh hDstFresh
            have hNotCtx : freshSem ∉ bindingKeys targetCtx :=
              λ h => hAvail (List.mem_append_left _ (List.mem_append_left _ h))
            have hAbsent : targetCtx freshSem = none := bindingKeysNone hNotCtx
            have hSemInSub : Sub targetCtx (if dir then rFn.inputType else lFn.inputType)
                (stripped (ambientScope semNames semTarget) true ⟨target, inQ, targetCaptures⟩) := by
              cases dir
              · exact .sub_trans hIn (quoteDstTargetApprox dst inQ)
              · exact quoteDstTargetApprox dst inQ
            have dst' := quoteDstOkExtend dst inQ hFreshCtx hFreshTarget hAbsent hDstFresh hSemInSub
            have imp' : quoteImpOk (withSlot semNames fresh freshSem) semRt impRt (srcN + 1)
                (captured.set (srcN + 1) (CompilerTyp.memberAlias fresh))
                (rawCap.set (srcN + 1) (CompilerTyp.memberAlias freshSem)) := by
              refine ⟨λ index inS => ?_⟩
              by_cases atB : srcN + 1 = index
              · subst index
                simp only [NatBindings.get, ↓reduceIte]
                exact ⟨fresh, freshSem, rfl, by simp [withSlot], some freshSem, rfl, rfl, hSemFresh⟩
              · simp only [NatBindings.get, ite_eq_right atB]
                have hM := imp.capMatch index (by omega)
                cases hC : captured index with
                | none =>
                  rw [hC] at hM
                  exact hM
                | some entry =>
                  rw [hC] at hM
                  obtain ⟨cKey, semSlot, hEq, hN, rawAlias, hRaw, hId, hNoRt⟩ := hM
                  have hLim := (lookupLimits hC).2.1
                  rw [hEq, CompilerTyp.memberAlias, CompilerTyp.exactMember, CompilerTyp.scopeIndex,
                    CompilerTyp.bindingIndex] at hLim
                  simp only [Nat.max_zero] at hLim
                  have neFresh : cKey ≠ fresh := by omega
                  exact ⟨cKey, semSlot, hEq, by simpa only [withSlot, ite_eq_right neFresh] using hN,
                    rawAlias, hRaw, hId, hNoRt⟩
            exact ihNode (stripDepth (body .only) (λ _ => .only)) (by omega) (body .only) rfl dst' imp' hQOut dir
          | .TOnlySelection owner =>
            cases owner with
            | val value =>
              cases value with
              | onlyTypeDef inner =>
                unfold quoteType.visit at hQ
                have has : Has targetCtx ⟨semRt, srcN, .val (.onlyTypeDef inner), rawCap⟩
                    (MemberType.asType ⟨semRt, ⟨srcN, inner, rawCap⟩, inner⟩) := .has_mem inner
                have hInner := ihNode (stripDepth inner (λ _ => .only)) (by rw [← hDepth, stripDepth]; omega)
                  inner rfl dst imp hQ dir
                simpa only [selection] using directedVia ⟨.sub_sel1 has, .sub_sel2 has⟩ hInner
              | lit _
              | fn _ _
              | fnPrimitive _ _ =>
                unfold quoteType.visit at hQ; cases hQ
            | ref carrier under =>
              unfold quoteType.visit at hQ
              dsimp only at hQ
              have hM := imp.capMatch under.sourceIndex.down (underIndexLe under rfl)
              cases hCap : captured.get under.sourceIndex.down with
              | some entry =>
                rw [hCap] at hQ hM
                obtain ⟨cKey, semSlot, rfl, hSemN, rawAlias, hRaw, hId, hNoRt⟩ := hM
                dsimp only [CompilerTyp.memberAlias, CompilerTyp.exactMember, CompilerTyp.declaredMember] at hQ
                simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte] at hQ
                cases hEx : CompilerTyp.combine false
                    (CompilerTyp.subtype ⟨cKey, .TOnlySelection (.ref (P' := SerialParams cKey) .only .same), .empty⟩
                      ⟨cKey, .TOnlySelection (.ref (P' := SerialParams cKey) .only .same), .empty⟩ context k)
                    (λ _ => CompilerTyp.subtype ⟨cKey, .TOnlySelection (.ref (P' := SerialParams cKey) .only .same), .empty⟩
                      ⟨cKey, .TOnlySelection (.ref (P' := SerialParams cKey) .only .same), .empty⟩ context k) with
                | outOfFuel => rw [hEx] at hQ; cases hQ
                | yield acc =>
                  rw [hEx] at hQ
                  cases acc with
                  | false => cases hQ
                  | true =>
                    have hFollow := quoteTypeNoneSound k dst (quoteSrcOkExact dst.ok .empty) hQ dir (.inl rfl)
                    obtain ⟨cE, hC⟩ := dst.ok.onlyBound cKey semSlot hSemN
                    obtain ⟨semSlot', sem, hSemN', _, hSemCtx, _⟩ := dst.ok.named cKey cE hC
                    cases Option.some.inj (hSemN.symm.trans hSemN')
                    have hFromRaw := referenceAliasRt (carrier := carrier) rfl hRaw hId hNoRt ⟨sem, hSemCtx⟩
                    have hFromAmb := strippedMemberAlias (dir := dir) dst.ok hSemN
                    cases dir
                    · exact .sub_trans hFollow (.sub_trans hFromAmb.1 hFromRaw.2)
                    · exact .sub_trans (.sub_trans hFromRaw.1 hFromAmb.2) hFollow
              | none =>
                rw [hCap] at hQ hM
                obtain ⟨hRawNone, hRtEq⟩ := hM
                cases hImp : impRt.get under.sourceIndex.down with
                | none => rw [hImp] at hQ; cases hQ
                | some value =>
                  rw [hImp] at hQ
                  rcases value with ⟨vN, vVal, vCap⟩
                  cases vVal with
                  | onlyTypeDef body =>
                    have hSemRtFound : semRt.get under.sourceIndex.down = some ⟨vN, .onlyTypeDef body, vCap⟩ :=
                      hRtEq.trans hImp
                    have hBodySc : typScoped (closureActive vCap .empty .empty) body := by
                      have hSelSc : typScoped (closureActive vCap .empty .empty)
                          (.TOnlySelection (.val (.onlyTypeDef body))) :=
                        quoteTypeInputScoped
                          (λ idx _ hB => by
                            rcases hB with hC | hI
                            · cases hC rfl
                            · exact .inl hI) hQ
                      cases hSelSc with
                      | selDef innerSc => exact innerSc
                    have hasRt : Has targetCtx ⟨semRt, srcN, .ref carrier under, rawCap⟩
                        (MemberType.asType ⟨vCap, ⟨vN, body, .empty⟩, body⟩) :=
                      .has_runtime rfl hRawNone hSemRtFound (.typing_mem body hBodySc) ⟨.empty, .member hBodySc hBodySc⟩
                    have hasVal : Has targetCtx ⟨vCap, vN, .val (.onlyTypeDef body), .empty⟩
                        (MemberType.asType ⟨vCap, ⟨vN, body, .empty⟩, body⟩) :=
                      .has_mem body
                    have hEquiv : Sub targetCtx (selection ⟨semRt, srcN, .ref carrier under, rawCap⟩)
                          (selection ⟨vCap, vN, .val (.onlyTypeDef body), .empty⟩) ∧
                        Sub targetCtx (selection ⟨vCap, vN, .val (.onlyTypeDef body), .empty⟩)
                          (selection ⟨semRt, srcN, .ref carrier under, rawCap⟩) :=
                      ⟨.sub_trans (.sub_sel1 hasRt) (.sub_sel2 hasVal),
                        .sub_trans (.sub_sel1 hasVal) (.sub_sel2 hasRt)⟩
                    have impVal : quoteImpOk semNames vCap vCap vN .empty .empty :=
                      ⟨λ _ _ => ⟨rfl, rfl⟩⟩
                    have hSub := ihFuel k (Nat.lt_succ_self k) dst impVal hQ dir
                    simpa only [selection] using directedVia hEquiv hSub
                  | lit _
                  | fn _ _
                  | fnPrimitive _ _ =>
                    cases k with
                    | zero => unfold quoteType at hQ; cases hQ
                    | succ _ => unfold quoteType quoteType.visit at hQ; cases hQ
      intro context targetCtx semNames semTarget target names targetCaptures dstAliases dstRt
        semRt impRt srcN captured rawCap node res dst imp hQ dir
      unfold quoteType at hQ
      exact hVisit node dst imp hQ dir

/-- Lookup in `captureAliases` produces `memberAlias index` precisely on the keys bound in `entries`. -/
private theorem captureAliasesGet {entries index} :
    captureAliases entries index = (entries index).map (λ _ => CompilerTyp.memberAlias index) := by
  induction entries with
  | empty => rfl
  | set previous key _ ih =>
    by_cases same : key = index
    · subst index
      simp [captureAliases, NatBindings.get]
    · simp only [captureAliases, NatBindings.get, ite_eq_right same]
      exact ih

/-- Lookup in `NatBindings.without` returns `none` at the removed key and preserves every other entry. -/
private theorem natBindingsWithoutGet {α : Type 2} (entries : NatBindings α) (target index : Nat) :
    entries.without target index = if index = target then none else entries index := by
  induction entries with
  | empty =>
    by_cases hEq : index = target <;> simp [NatBindings.without, NatBindings.get, hEq]
  | set previous key entry ih =>
    unfold NatBindings.without
    dsimp only
    by_cases hSkip : (key == target) = true
    · have hKT : key = target := eq_of_beq hSkip
      simp only [hSkip, ↓reduceIte]
      rw [ih]
      by_cases hEq : index = target
      · simp [hEq]
      · have hNe : key ≠ index := by omega
        simp [hEq, NatBindings.get, ite_eq_right hNe]
    · simp only [hSkip, Bool.false_eq_true, ↓reduceIte]
      by_cases hKI : key = index
      · subst index
        have hNe : key ≠ target := λ eq => hSkip (by rw [eq, beq_self_eq_true])
        simp [NatBindings.get, hNe]
      · simp only [NatBindings.get, ite_eq_right hKI]
        exact ih

/-- Canonical slot renaming mapping each compiler hypothetical key to itself. -/
private def inferSemNames (context : NatBindings CompilerTyp) : SlotMap :=
  λ index => (context index).map (λ _ => index)

/-- Invariant linking compiler bindings, semantic runtime, and semantic context during `AST.infer`. -/
private structure inferEnvOk (bindings : CompilerBindings) (semRt : ExeBindings)
    (semCtx : NatBindings SemTyp) (level : Nat) : Prop where
  keysBounded : ∀ (index : Nat) (entry : CompilerTyp) (_found : bindings.types index = some entry),
    index ≤ level ∧ CompilerTyp.scopeIndex entry ≤ level ∧ exactCaptures entry
  runtimeMatch : ∀ (index : Nat),
    match bindings.types index with
    | none => semRt index = bindings.runtime index ∧ semCtx index = none
    | some entry =>
      semRt index = none ∧
      ∃ (sem : SemTyp), semCtx index = some sem ∧
        Sub semCtx sem (.closure .empty entry) ∧ Sub semCtx (.closure .empty entry) sem

section

variable {semCtx level}

/-- Soundness of `lattice false` (`TAnd` with `.TBot`/`.TLit` simplification) for semantic meets. -/
private theorem latticeMeetSub {r₁ r₂} {a b : Typ level}
    (h₁ : Sub semCtx r₁ (.closure .empty (uncaptured a)))
    (h₂ : Sub semCtx r₂ (.closure .empty (uncaptured b))) :
    Sub semCtx (.meet r₁ r₂) (.closure .empty (uncaptured (lattice false a b))) := by
  unfold lattice
  cases a <;> cases b <;>
    first
    | exact .sub_and11 h₁
    | exact .sub_and12 h₂
    | exact .sub_trans (.sub_and2 (.sub_and11 h₁) (.sub_and12 h₂)) .sub_and_close

/-- Soundness of `lattice true` (`TOr` with `.TBot`/`.TLit` simplification) for semantic joins. -/
private theorem latticeJoinSub {r₁ r₂} {a b : Typ level}
    (h₁ : Sub semCtx r₁ (.closure .empty (uncaptured a)))
    (h₂ : Sub semCtx r₂ (.closure .empty (uncaptured b))) :
    Sub semCtx (.join r₁ r₂) (.closure .empty (uncaptured (lattice true a b))) := by
  unfold lattice
  cases a <;> cases b <;>
    first
    | exact .sub_or1 (.sub_trans h₁ (.sub_bot _)) h₂
    | exact .sub_or1 h₁ (.sub_trans h₂ (.sub_bot _))
    | exact .sub_or1 h₁ h₂
    | exact .sub_trans (.sub_or1 (.sub_or21 h₁) (.sub_or22 h₂)) .sub_or_close

/-- `lattice` preserves `typScoped`. -/
private theorem latticeScoped {active u} {a b : Typ level}
    (ha : typScoped active a) (hb : typScoped active b) :
    typScoped active (lattice u a b) := by
  unfold lattice
  cases a <;> cases b <;> cases u <;>
    first
    | exact .bot
    | exact .lit
    | exact ha
    | exact hb
    | exact .and ha hb
    | exact .or ha hb

variable {bindings semRt} (env : inferEnvOk bindings semRt semCtx level)
include env

/-- Every slot present in `bindings.types` is active in `semCtx`. -/
private theorem inferEnvCtxActive {index entry} (found : bindings.types index = some entry) :
    closureActive .empty semCtx .empty index := by
  have hM := env.runtimeMatch index
  rw [found] at hM
  obtain ⟨_, sem, hSem, _, _⟩ := hM
  exact .inr (by simp [hSem])

/-- Every slot captured as an alias or present in `bindings.runtime` is active in `(semRt, semCtx)`. -/
private theorem inferEnvActive {index}
    (bound : captureAliases bindings.types index ≠ none ∨ bindings.runtime index ≠ none) :
    closureActive semRt semCtx .empty index := by
  have hM := env.runtimeMatch index
  cases hC : bindings.types index with
  | some _ =>
    rw [hC] at hM
    obtain ⟨_, sem, hSem, _, _⟩ := hM
    exact .inr (by simp [hSem])
  | none =>
    rw [hC] at hM
    rcases bound with hCap | hRt
    · rw [captureAliasesGet, hC] at hCap
      exact absurd rfl hCap
    · exact .inl (by rw [hM.1]; exact hRt)

/-- Build `rawAgreement` at the canonical `inferSemNames` scope for any capture map. -/
private theorem inferRawAgreement (captures : NatBindings CompilerTyp) :
    rawAgreement semCtx (ambientScope (inferSemNames bindings.types) level) captures captures := by
  refine ⟨λ index slot named => ?_, (λ _ _ h => by cases h), λ _ _ => rfl⟩
  dsimp only [ambientScope, inferSemNames] at named
  cases hC : bindings.types index with
  | none => rw [hC] at named; cases named
  | some entry =>
    rw [hC] at named
    cases Option.some.inj named
    have hM := env.runtimeMatch index
    rw [hC] at hM
    obtain ⟨_, sem, hSem, _, _⟩ := hM
    exact ⟨rfl, (env.keysBounded index entry hC).1, rfl, sem, hSem⟩

/-- Any exact-capture compiler type lies below its covariant stripping in `inferEnvOk`. -/
private theorem inferRawStrip (exact : exactCaptures typ) :
    Sub semCtx (.closure .empty typ) (stripped (ambientScope (inferSemNames bindings.types) level) true typ) := by
  rcases typ with ⟨tN, tVal, tCap⟩
  exact stripApprox tVal tCap tCap (inferRawAgreement env tCap) exact true

/-- Every hypothetically bound slot in `inferEnvOk` is absent from the semantic runtime. -/
private theorem inferEnvNoRt {index entry} (found : bindings.types index = some entry) :
    semRt index = none := by
  have hM := env.runtimeMatch index
  rw [found] at hM
  exact hM.1

/-- Build `ctxOk` from `inferEnvOk`. -/
private theorem inferCtxOk :
    ctxOk bindings.types semCtx (inferSemNames bindings.types) level := by
  refine ⟨λ index entry found => (env.keysBounded index entry found).2.2, ?_, ?_⟩
  · intro index entry found
    have hM := env.runtimeMatch index
    rw [found] at hM
    obtain ⟨_, sem, hSem, hSub, _⟩ := hM
    refine ⟨index, sem, by simp [inferSemNames, found], (env.keysBounded index entry found).1, hSem, ?_⟩
    exact .sub_trans hSub (inferRawStrip env (env.keysBounded index _ found).2.2)
  · intro index slot named
    dsimp only [inferSemNames] at named
    cases hC : bindings.types index with
    | none => rw [hC] at named; cases named
    | some entry => exact ⟨entry, rfl⟩

/-- Build `quoteDstOk` from `inferEnvOk` for any target runtime absent on hypothetical keys. -/
private theorem inferDstOk {dstRt}
    (dstRtOk : ∀ (index : Nat) (entry : CompilerTyp) (_found : bindings.types index = some entry), dstRt index = none) :
    quoteDstOk bindings.types semCtx (inferSemNames bindings.types) level level id .empty .empty dstRt := by
  refine ⟨inferCtxOk env, .empty, ?_, ?_⟩
  · intro index entry found
    exact ⟨(env.keysBounded index entry found).1, index, by simp [inferSemNames, found], rfl, dstRtOk index entry found⟩
  · intro slot _ semSlot named
    dsimp only [inferSemNames] at named
    cases hC : bindings.types slot with
    | none => rw [hC] at named; cases named
    | some entry =>
      rw [hC] at named
      cases Option.some.inj named
      exact ⟨rfl, dstRtOk slot entry hC⟩

/-- Build `quoteImpOk` for `resolveType` from `inferEnvOk`. -/
private theorem inferImpOk :
    quoteImpOk (inferSemNames bindings.types) semRt bindings.runtime level (captureAliases bindings.types) .empty := by
  refine ⟨λ index _ => ?_⟩
  rw [captureAliasesGet]
  have hM := env.runtimeMatch index
  cases hC : bindings.types index with
  | none =>
    rw [hC] at hM
    exact ⟨rfl, hM.1⟩
  | some entry =>
    rw [hC] at hM
    exact ⟨index, index, rfl, by simp [inferSemNames, hC], none, rfl, rfl, hM.1⟩

/-- Soundness of `CompilerTyp.applyFnType` for `Calls` and output scoping in `AST.infer`'s application rule. -/
private theorem inferApplyCallsSound {arg : Trm level} {argType applyFuel} (argExact : exactCaptures argType) :
    ∀ (k : Nat) {bounds self resTyp}
      (_selfExact : exactCaptures self) (_boundsInCtx : allKeysInCtx bindings.types bounds)
      (_found : CompilerTyp.applyFnType self bindings.types bounds
        (λ input output =>
          (argType.subtype input bindings.types applyFuel).flatMap (λ accepted =>
            if !accepted then .yield none else
              (argType.subtype ⟨level, .TBot, .empty⟩ bindings.types applyFuel).flatMap (λ isBot =>
                if isBot then .yield (some .TBot) else
                  let alias :=
                    match arg with
                    | .pure (.ref _ under) =>
                      (bindings.types under.sourceIndex.down).map (λ _ => CompilerTyp.memberAlias under.sourceIndex.down)
                    | _ => none
                  quoteType (CompilerTyp.instantiate output (alias.getD argType)) none bindings.types level id .empty
                    (applyFuel + 1) (if alias.isNone then some output.n else none))))
        lattice .TBot k = .yield (some resTyp)),
      (argType.subtype ⟨level, .TBot, .empty⟩ bindings.types applyFuel = .yield true ∨
        ∃ resSem,
          Calls semRt semCtx arg (.closure .empty argType)
            (stripped (ambientScope (inferSemNames bindings.types) level) true self) resSem ∧
          Sub semCtx resSem (.closure .empty (uncaptured resTyp))) ∧
        typScoped (closureActive .empty semCtx .empty) resTyp := by
  let semNames := inferSemNames bindings.types
  let sc := ambientScope semNames level
  let ok := inferCtxOk env
  let alias :=
    match arg with
    | .pure (.ref _ under) =>
      (bindings.types under.sourceIndex.down).map (λ _ => CompilerTyp.memberAlias under.sourceIndex.down)
    | _ => none
  let apply (input output : CompilerTyp) : Rec.Outcome (Option (Typ level)) :=
    (argType.subtype input bindings.types applyFuel).flatMap (λ accepted =>
      if !accepted then .yield none else
        (argType.subtype ⟨level, .TBot, .empty⟩ bindings.types applyFuel).flatMap (λ isBot =>
          if isBot then .yield (some .TBot) else
            quoteType (CompilerTyp.instantiate output (alias.getD argType)) none bindings.types level id .empty
              (applyFuel + 1) (if alias.isNone then some output.n else none)))
  intro k bounds self resTyp selfExact boundsInCtx found
  let head (typ : CompilerTyp) : Rec.Outcome (Option (Typ level)) :=
    match typ.value with
    | .TBot => .yield (some .TBot)
    | .TFn input output => apply { typ with value := input } ⟨typ.n + 1, output.apply .only, typ.captured⟩
    | _ => .yield none
  have hProj : CompilerTyp.project self bindings.types bounds head lattice false k = .yield (some resTyp) :=
    (CompilerTyp.applyFnType.eq_def self bindings.types bounds apply lattice .TBot k).symm.trans found
  clear found
  revert bounds self resTyp selfExact boundsInCtx hProj
  induction k using Nat.strongRecOn with
  | ind k ihK =>
    intro bounds self resTyp selfExact boundsInCtx found
    cases k with
    | zero =>
      have h0 := (CompilerTyp.project.eq_def self bindings.types bounds head lattice false 0).symm.trans found
      cases h0
    | succ k' =>
      have ihMem : ∀ (j : Nat) (_lt : j < k'), memberBoundsSoundAt j :=
        λ j _ => (subtypeWithSound j).memberBounds
      have found := (CompilerTyp.project.eq_def self bindings.types bounds head lattice false (k' + 1)).symm.trans found
      dsimp only [Rec.Outcome.flatMap] at found
      let inv (r : Typ level) : Prop :=
        (argType.subtype ⟨level, .TBot, .empty⟩ bindings.types applyFuel = .yield true ∨
          ∃ resSem, Calls semRt semCtx arg (.closure .empty argType) (stripped sc true self) resSem ∧
            Sub semCtx resSem (.closure .empty (uncaptured r))) ∧
          typScoped (closureActive .empty semCtx .empty) r
      have hDirect : ∀ (r : Typ level)
          (_hDir : (match self.value with
            | .TOnlySelection value =>
              CompilerTyp.withSelection value self.captured bindings.types bounds none
                (λ (_, upper) => CompilerTyp.project upper bindings.types bounds head lattice false k') k'
            | .TAnd left right =>
              mergeResults false (lattice false)
                (CompilerTyp.project { self with value := left } bindings.types bounds head lattice false k')
                (λ _ => CompilerTyp.project { self with value := right } bindings.types bounds head lattice false k')
            | .TOr left right =>
              mergeResults true (lattice true)
                (CompilerTyp.project { self with value := left } bindings.types bounds head lattice false k')
                (λ _ => CompilerTyp.project { self with value := right } bindings.types bounds head lattice false k')
            | _ => head self) = .yield (some r)), inv r := by
        intro r hDir
        rcases self with ⟨sN, sVal, sCap⟩
        cases sVal with
        | TBot =>
          dsimp only [head] at hDir
          cases Option.some.inj (Rec.Outcome.yield.inj hDir)
          refine ⟨.inr ⟨.closure semRt (uncaptured (.TBot : Typ level)), ?_, .sub_bot _⟩, .bot⟩
          dsimp only [sc, ambientScope, stripped, aliasCaptures]
          rw [stripTyp]
          exact .bottom
        | TFn input output =>
          dsimp only [head, apply, Rec.Outcome.flatMap] at hDir
          cases hAcc : argType.subtype ⟨sN, input, sCap⟩ bindings.types applyFuel with
          | outOfFuel => rw [hAcc] at hDir; cases hDir
          | yield acc =>
            rw [hAcc] at hDir
            cases acc with
            | false => cases hDir
            | true =>
              cases hBot : argType.subtype ⟨level, .TBot, .empty⟩ bindings.types applyFuel with
              | outOfFuel => rw [hBot] at hDir; cases hDir
              | yield isB =>
                rw [hBot] at hDir
                cases isB with
                | true =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hDir
                  cases Option.some.inj (Rec.Outcome.yield.inj hDir)
                  exact ⟨.inl hBot, .bot⟩
                | false =>
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hDir
                  obtain ⟨attempt, hAtt⟩ := subtypeAttempt hAcc
                  have hSubArgIn : Sub semCtx (stripped sc true argType) (stripped sc false ⟨sN, input, sCap⟩) :=
                    (subtypeWithSound attempt).subtypeWith ok argExact (exactCapturesValue selfExact)
                      (allKeysInCtxSelf _) (allKeysInCtxSelf _) hAtt
                  have hRawArg : Sub semCtx (.closure .empty argType) (stripped sc true argType) :=
                    inferRawStrip env argExact
                  have hAccepts : Sub semCtx (.closure .empty argType)
                      (stripFunction sc true ⟨sN, input, sCap⟩ (output.apply .only)).inputType :=
                    .sub_trans hRawArg hSubArgIn
                  dsimp only [inv]
                  rw [strippedFn]
                  let fn := stripFunction sc true ⟨sN, input, sCap⟩ (output.apply .only)
                  let mkScope (al : Nat) : StripScope :=
                    ⟨level + 1, semNames, withSlot (λ _ => none) (sN + 1) (level + 1),
                      (.empty : NatBindings _).set (level + 1) ⟨al⟩⟩
                  have hEqOpen : ∀ (al : Nat) (val : CompilerTyp),
                      stripped (mkScope al) true ⟨sN + 1, output.apply .only, sCap.set (sN + 1) val⟩ = fn.openOutput al := by
                    intro al val
                    dsimp only [stripped, mkScope, fn, stripFunction, FunctionType.openOutput,
                      CompilerTyp.instantiate, aliasCaptures, sc, ambientScope]
                    rw [stripTypSetLocal (output.apply .only) sCap ⟨level + 1, by simp [withSlot]⟩]
                    rfl
                  have hBuildSrc : ∀ (semCtx' : NatBindings SemTyp) (al : Nat) (val : CompilerTyp) (avoid : Option Nat)
                      (_hWeaken : ∀ (i : Nat) (e : SemTyp) (_f : semCtx i = some e), semCtx' i = some e)
                      (_hAvBound : ∀ (av : Nat) (_eq : avoid = some av), av ≤ sN + 1)
                      (_hNotOther : ∀ (idx : Nat) (_ne : sN + 1 ≠ idx), avoid ≠ some idx)
                      (_hAtB :
                        if avoid = some (sN + 1) then
                          exactCaptures val ∧ ∃ (localSlot argSem : Nat),
                            (mkScope al).locals (sN + 1) = some localSlot ∧ localSlot ≤ (mkScope al).target ∧
                            (mkScope al).aliases localSlot = some ⟨argSem⟩ ∧ semCtx' argSem = some (.closure .empty val) ∧
                            Sub semCtx' (.closure .empty val) (stripped (ambientScope semNames level) true val)
                        else
                          ∃ (m : Nat) (body : Typ m) (cap : NatBindings CompilerTyp),
                            val = ⟨m, .TOnlyMember body body, cap⟩ ∧ ExactCapturesBindings cap ∧
                            match (mkScope al).locals (sN + 1) with
                            | none =>
                              ∀ (k : Nat) (_inKey : k ≤ CompilerTyp.scopeIndex val),
                                pairedSlots semCtx' { mkScope al with locals := λ _ => none } (ambientScope semNames level)
                                  ((mkScope al).names k) (semNames k)
                            | some localSlot =>
                              localSlot ≤ (mkScope al).target ∧ ∃ (cKey semSlot : Nat),
                                val = CompilerTyp.memberAlias cKey ∧ semNames cKey = some semSlot ∧
                                (((mkScope al).aliases localSlot).getD ⟨localSlot⟩).down = semSlot),
                      quoteSrcOk bindings.types semCtx' semNames level (mkScope al) (sN + 1)
                        (sCap.set (sN + 1) val) avoid := by
                    intro semCtx' al val avoid hWeaken hAvBound hNotOther hAtB
                    refine ⟨hAvBound, ?_, ?_⟩
                    · intro idx _ e f _
                      have hFits := (env.keysBounded idx e f).1
                      have neTop : level + 1 ≠ idx := by omega
                      exact ⟨idx, by simp [mkScope, semNames, inferSemNames, f], Nat.le_succ_of_le hFits,
                        by simp [mkScope, NatBindings.get, ite_eq_right neTop], by simp [semNames, inferSemNames, f]⟩
                    · intro idx
                      by_cases atB : sN + 1 = idx
                      · subst idx
                        simpa only [NatBindings.get, ↓reduceIte] using hAtB
                      · simp only [NatBindings.get, ite_eq_right atB]
                        cases hC : sCap idx with
                        | none => simp [mkScope, withSlot, ite_eq_right (Ne.symm atB)]
                        | some e =>
                          simp only [hNotOther idx atB, ↓reduceIte]
                          obtain ⟨eSc, eBody, eCap, hEq, hCapEx⟩ := exactLookup selfExact hC
                          refine ⟨eSc, eBody, eCap, hEq, hCapEx, ?_⟩
                          simp only [mkScope, withSlot, ite_eq_right (Ne.symm atB)]
                          intro key _
                          dsimp only [ambientScope, semNames, inferSemNames]
                          cases hKey : bindings.types key with
                          | none => exact .absent
                          | some kE =>
                            have hKeyFit := (env.keysBounded key kE hKey).1
                            have neTop : level + 1 ≠ key := by omega
                            have hKM := env.runtimeMatch key
                            rw [hKey] at hKM
                            obtain ⟨_, kSem, hkSem, _, _⟩ := hKM
                            exact .present (Nat.le_succ_of_le hKeyFit) hKeyFit
                              (by simp [NatBindings.get, ite_eq_right neTop]) ⟨kSem, hWeaken key kSem hkSem⟩
                  cases hAl : alias with
                  | some al =>
                    rw [hAl] at hDir
                    simp only [Option.getD_some, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hDir
                    cases hArgForm : arg with
                    | apply _ _ => dsimp only [alias] at hAl; rw [hArgForm] at hAl; cases hAl
                    | pure owner =>
                      cases owner with
                      | val _ => dsimp only [alias] at hAl; rw [hArgForm] at hAl; cases hAl
                      | ref carrier under =>
                        dsimp only [alias] at hAl
                        rw [hArgForm] at hAl
                        dsimp only at hAl
                        cases hBind : bindings.types under.sourceIndex.down with
                        | none => rw [hBind] at hAl; cases hAl
                        | some entry =>
                          rw [hBind] at hAl
                          cases Option.some.inj hAl
                          have hM := env.runtimeMatch under.sourceIndex.down
                          rw [hBind] at hM
                          obtain ⟨hNoRt, sem, hSemCtx, _, _⟩ := hM
                          refine ⟨.inr ⟨fn.openOutput under.sourceIndex.down, .arrow_ref hAccepts hNoRt rfl hSemCtx, ?_⟩,
                            quoteTypeOutputScoped (applyFuel + 1) (λ _ _ f => inferEnvCtxActive env f) hDir⟩
                          have hSrc := hBuildSrc semCtx under.sourceIndex.down
                            (CompilerTyp.memberAlias under.sourceIndex.down) none
                            (λ _ _ f => f) (λ _ h => by cases h) (λ _ _ h => by cases h) (by
                              simp only [reduceCtorEq, ↓reduceIte]
                              refine ⟨under.sourceIndex.down,
                                .TOnlySelection (.ref (P' := SerialParams under.sourceIndex.down) .only .same),
                                .empty, rfl, .empty, ?_⟩
                              simp only [mkScope, withSlot, ↓reduceIte]
                              exact ⟨Nat.le_refl _, under.sourceIndex.down, under.sourceIndex.down, rfl,
                                by simp [semNames, inferSemNames, hBind], by simp [NatBindings.get]⟩)
                          have hQSub := quoteTypeNoneSound (applyFuel + 1) (inferDstOk (dstRt := .empty) env (λ _ _ _ => rfl)) hSrc hDir true (.inl rfl)
                          rw [hEqOpen] at hQSub
                          exact hQSub
                  | none =>
                    rw [hAl] at hDir
                    simp only [Option.getD_none, Option.isNone_none, ↓reduceIte] at hDir
                    have hArrowOut : ∀ (fresh : Nat) (_avail : fresh ∉ bindingKeys semCtx),
                        Sub (semCtx.set fresh (.closure .empty argType)) (fn.openOutput fresh)
                          (.closure .empty (uncaptured r)) := by
                      intro fresh avail
                      have hAbsent : semCtx fresh = none := bindingKeysNone avail
                      have hWeaken : ∀ (i : Nat) (e : SemTyp) (_f : semCtx i = some e),
                          (semCtx.set fresh (.closure .empty argType)) i = some e :=
                        λ _ _ f => natBindingsSetWeaken hAbsent f
                      have hSrc := hBuildSrc (semCtx.set fresh (.closure .empty argType)) fresh argType (some (sN + 1))
                        hWeaken (λ av eq => by cases Option.some.inj eq; exact Nat.le_refl _)
                        (λ idx ne eq => ne (Option.some.inj eq)) (by
                          simp only [↓reduceIte]
                          exact ⟨argExact, level + 1, fresh, by simp [mkScope, withSlot], Nat.le_refl _,
                            by simp [mkScope, NatBindings.get], by simp [NatBindings.get], subWeaken hRawArg hWeaken⟩)
                      have hQSub := quoteTypeNoneSound (applyFuel + 1)
                        (quoteDstOkWeaken (inferDstOk (dstRt := .empty) env (λ _ _ _ => rfl)) hAbsent) hSrc hDir true (.inr rfl)
                      rw [hEqOpen] at hQSub
                      exact hQSub
                    exact ⟨.inr ⟨.closure .empty (uncaptured r),
                      .arrow hAccepts (bindingKeys semCtx) (λ fresh avail _ => hArrowOut fresh avail),
                      quoteTypeRefl (applyFuel + 1) (inferDstOk (dstRt := .empty) env (λ _ _ _ => rfl)) hDir⟩,
                      quoteTypeOutputScoped (applyFuel + 1) (λ _ _ f => inferEnvCtxActive env f) hDir⟩
        | TOnlySelection value =>
          obtain ⟨⟨selL, selU⟩, _, uEx, _, hUp, _, hUse⟩ := withSelectionSound ihMem ok selfExact boundsInCtx
            (λ _ eq _ _ _ => by cases eq) (by intro h; cases h) hDir
          dsimp only at hUse
          obtain ⟨hCallOrBot, hSc⟩ := ihK k' (Nat.lt_succ_self k') uEx boundsInCtx hUse
          exact ⟨hCallOrBot.imp id (λ ⟨resSem, hCall, hSub⟩ => ⟨resSem, .narrow hUp hCall, hSub⟩), hSc⟩
        | TAnd left right =>
          have hOpenL : Sub semCtx (stripped sc true ⟨sN, .TAnd left right, sCap⟩) (stripped sc true ⟨sN, left, sCap⟩) := by
            dsimp only [sc, ambientScope, stripped, aliasCaptures]
            rw [stripTyp]
            exact .sub_trans .sub_and_open (.sub_and11 (strippedRefl ok true ⟨sN, left, sCap⟩))
          have hOpenR : Sub semCtx (stripped sc true ⟨sN, .TAnd left right, sCap⟩) (stripped sc true ⟨sN, right, sCap⟩) := by
            dsimp only [sc, ambientScope, stripped, aliasCaptures]
            rw [stripTyp]
            exact .sub_trans .sub_and_open (.sub_and12 (strippedRefl ok true ⟨sN, right, sCap⟩))
          rcases mergeResultsFalse hDir with hL | hR | ⟨r₁, r₂, hL, hR, rfl⟩
          · obtain ⟨hCallOrBot, hSc⟩ := ihK k' (Nat.lt_succ_self k') (exactCapturesValue selfExact) boundsInCtx hL
            exact ⟨hCallOrBot.imp id (λ ⟨resSem, hCall, hSub⟩ => ⟨resSem, .narrow hOpenL hCall, hSub⟩), hSc⟩
          · obtain ⟨hCallOrBot, hSc⟩ := ihK k' (Nat.lt_succ_self k') (exactCapturesValue selfExact) boundsInCtx hR
            exact ⟨hCallOrBot.imp id (λ ⟨resSem, hCall, hSub⟩ => ⟨resSem, .narrow hOpenR hCall, hSub⟩), hSc⟩
          · obtain ⟨h₁, hSc₁⟩ := ihK k' (Nat.lt_succ_self k') (exactCapturesValue selfExact) boundsInCtx hL
            obtain ⟨h₂, hSc₂⟩ := ihK k' (Nat.lt_succ_self k') (exactCapturesValue selfExact) boundsInCtx hR
            refine ⟨?_, latticeScoped hSc₁ hSc₂⟩
            rcases h₁ with hB | ⟨res₁, hCall₁, hSub₁⟩
            · exact .inl hB
            · rcases h₂ with hB | ⟨res₂, hCall₂, hSub₂⟩
              · exact .inl hB
              · exact .inr ⟨.meet res₁ res₂, .meet (.narrow hOpenL hCall₁) (.narrow hOpenR hCall₂),
                  latticeMeetSub hSub₁ hSub₂⟩
        | TOr left right =>
          obtain ⟨r₁, r₂, hL, hR, rfl⟩ := mergeResultsTrue hDir
          obtain ⟨h₁, hSc₁⟩ := ihK k' (Nat.lt_succ_self k') (exactCapturesValue selfExact) boundsInCtx hL
          obtain ⟨h₂, hSc₂⟩ := ihK k' (Nat.lt_succ_self k') (exactCapturesValue selfExact) boundsInCtx hR
          have hOpen : Sub semCtx (stripped sc true ⟨sN, .TOr left right, sCap⟩)
              (.join (stripped sc true ⟨sN, left, sCap⟩) (stripped sc true ⟨sN, right, sCap⟩)) := by
            dsimp only [sc, ambientScope, stripped, aliasCaptures]
            rw [stripTyp]
            exact .sub_or_open
          refine ⟨?_, latticeScoped hSc₁ hSc₂⟩
          rcases h₁ with hB | ⟨res₁, hCall₁, hSub₁⟩
          · exact .inl hB
          · rcases h₂ with hB | ⟨res₂, hCall₂, hSub₂⟩
            · exact .inl hB
            · exact .inr ⟨.join res₁ res₂, .narrow hOpen (.join hCall₁ hCall₂), latticeJoinSub hSub₁ hSub₂⟩
        | TTop
        | TLit
        | TOnlyMember _ _ =>
          dsimp only [head] at hDir; cases hDir
      split at found
      · case h_1 mayInherit _ =>
        cases hMay : mayInherit.down
        · simp only [hMay, Bool.not_false, ↓reduceIte] at found
          exact hDirect resTyp found
        · simp only [hMay, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at found
          have hViaOk : ∀ (r₁ : Rec.Outcome (Option (Typ level)))
              (r₂ : (_unit : Unit) → Rec.Outcome (Option (Typ level)))
              (_hr₁ : ∀ (r : Typ level) (_h : r₁ = .yield (some r)), inv r)
              (_hr₂ : ∀ (r : Typ level) (_h : r₂ () = .yield (some r)), inv r)
              (r : Typ level) (_hM : mergeResults false (lattice false) r₁ r₂ = .yield (some r)), inv r := by
            intro r₁ r₂ hr₁ hr₂ r hM
            rcases mergeResultsFalse hM with h1 | h2 | ⟨a, b, h1, h2, rfl⟩
            · exact hr₁ r h1
            · exact hr₂ r h2
            · obtain ⟨h₁, hSc₁⟩ := hr₁ a h1
              obtain ⟨h₂, hSc₂⟩ := hr₂ b h2
              refine ⟨?_, latticeScoped hSc₁ hSc₂⟩
              rcases h₁ with hB | ⟨res₁, hCall₁, hSub₁⟩
              · exact .inl hB
              · rcases h₂ with hB | ⟨res₂, hCall₂, hSub₂⟩
                · exact .inl hB
                · exact .inr ⟨.meet res₁ res₂, .meet hCall₁ hCall₂, latticeMeetSub hSub₁ hSub₂⟩
          have hVia : ∀ (r : Typ level)
              (_h : CompilerTyp.viaBounds bindings.types bounds none (mergeResults false (lattice false))
                (λ lower upper remaining =>
                  andThen (CompilerTyp.project upper bindings.types remaining head lattice false k') (λ value =>
                    (CompilerTyp.subtypeWith self lower bindings.types remaining remaining k').map
                      (λ acc => if acc.down then some value else none))) k' false bounds = .yield (some r)),
              inv r :=
            viaBoundsSound (λ j _ => subtypeWithSound j) ok boundsInCtx
              (λ _ h => by cases h) (λ _ h => by cases h) hViaOk
              (λ lower upper remaining lEx uEx remInCtx _ hLU r hUse => by
                obtain ⟨val, hApp, hMap⟩ := andThenSome hUse
                dsimp only [Rec.Outcome.map] at hMap
                cases hSub : CompilerTyp.subtypeWith self lower bindings.types remaining remaining k' with
                | outOfFuel => rw [hSub] at hMap; cases hMap
                | yield acc =>
                  rw [hSub] at hMap
                  cases hAccVal : acc.down
                  · simp only [hAccVal, Bool.false_eq_true, ↓reduceIte] at hMap; cases hMap
                  · simp only [hAccVal, ↓reduceIte] at hMap
                    cases Option.some.inj (Rec.Outcome.yield.inj hMap)
                    obtain ⟨hCallUp, hScUp⟩ := ihK k' (Nat.lt_succ_self k') uEx remInCtx hApp
                    have hSubSelf := (subtypeWithSound k').subtypeWith ok selfExact lEx remInCtx remInCtx
                      (by cases acc; cases hAccVal; exact hSub)
                    exact ⟨hCallUp.imp id (λ ⟨resSem, hCall, hSub⟩ =>
                      ⟨resSem, .narrow (.sub_trans hSubSelf hLU) hCall, hSub⟩), hScUp⟩)
              boundsInCtx
          exact hViaOk _ _ hDirect hVia resTyp found
      · cases found

/-- Build `quoteDstOk` after binding slot `level + 1` to a fresh semantic slot `freshSem`. -/
private theorem inferDstOkFresh {dstRt freshSem} (entry : Typ level)
    (dstRtOk : ∀ (index : Nat) (e : CompilerTyp) (_found : bindings.types index = some e), dstRt index = none)
    (absent : semCtx freshSem = none) (dstRtFresh : dstRt freshSem = none) :
    quoteDstOk (bindings.types.set (level + 1) (uncaptured entry))
      (semCtx.set freshSem (.closure .empty (uncaptured entry)))
      (withSlot (inferSemNames bindings.types) (level + 1) freshSem)
      (max level freshSem) (level + 1) id .empty ((.empty : NatBindings _).set (level + 1) ⟨freshSem⟩) dstRt := by
  have hFit : CompilerTyp.scopeIndex (uncaptured entry) < level + 1 := by
    rw [uncaptured, CompilerTyp.scopeIndex, CompilerTyp.bindingIndex]; omega
  have ok' := ctxOkExtendSub (inferCtxOk env) (λ index e hOld => Nat.lt_succ_of_le (env.keysBounded index e hOld).2.1)
    (uncapturedOkBelow hFit) .empty absent (inferRawStrip env .empty)
  refine ⟨ok', .empty, ?_, ?_⟩
  · intro index e found
    by_cases same : level + 1 = index
    · subst index
      exact ⟨Nat.le_refl _, freshSem, by simp [withSlot], by simp [NatBindings.get], dstRtFresh⟩
    · have hOld : bindings.types index = some e := by simpa only [NatBindings.get, ite_eq_right same] using found
      have hFit := (env.keysBounded index e hOld).1
      exact ⟨Nat.le_succ_of_le hFit, index, by simp [withSlot, ite_eq_right (Ne.symm same), inferSemNames, hOld],
        by simp [NatBindings.get, ite_eq_right same], dstRtOk index e hOld⟩
  · intro slot _ semSlot named
    by_cases same : level + 1 = slot
    · subst slot
      simp only [withSlot, ↓reduceIte, Option.some.injEq] at named
      subst semSlot
      exact ⟨by simp [NatBindings.get], dstRtFresh⟩
    · simp only [withSlot, ite_eq_right (Ne.symm same), inferSemNames] at named
      cases hC : bindings.types slot with
      | none => rw [hC] at named; cases named
      | some e =>
        rw [hC] at named
        cases Option.some.inj named
        exact ⟨by simp [NatBindings.get, ite_eq_right same], dstRtOk slot e hC⟩

end

/-- Generalized soundness of `AST.infer` across arbitrary well-linked hypothetical and runtime contexts. -/
private theorem inferGeneralSound (budget : Nat) :
    ∀ {n} {self : Trm n} {bindings semRt semCtx typ}
      (_env : inferEnvOk bindings semRt semCtx n)
      (_inferred : self.infer bindings budget = .yield (some typ)),
      HasType semRt semCtx self (.closure .empty typ) ∧ exactCaptures typ ∧
        semScoped semCtx (.closure .empty typ) := by
  induction budget using Nat.strongRecOn with
  | ind budget ih =>
    cases budget with
    | zero =>
      intro _ _ _ _ _ _ _ hInf
      unfold infer at hInf; cases hInf
    | succ k =>
      intro n self bindings semRt semCtx typ env hInf
      unfold infer at hInf
      dsimp only at hInf
      match self with
      | .pure (.val value) =>
        match value with
        | .lit repr =>
          cases Option.some.inj (Rec.Outcome.yield.inj hInf)
          exact ⟨.typing_sub (.typing_lit repr) .sub_lit, .empty, .empty, .lit⟩
        | .onlyTypeDef body =>
          obtain ⟨body', hRes, rfl⟩ := mapOptionSome hInf
          unfold resolveType at hRes
          have hUp := quoteTypeImportsSound (k + 1) (inferDstOk (dstRt := .empty) env (λ _ _ _ => rfl)) (inferImpOk env) hRes true
          have hDn := quoteTypeImportsSound (k + 1) (inferDstOk (dstRt := .empty) env (λ _ _ _ => rfl)) (inferImpOk env) hRes false
          have hBodySc := quoteTypeInputScoped (λ _ _ hB => inferEnvActive env hB) hRes
          have hBody'Sc := quoteTypeOutputScoped (k + 1) (λ _ _ f => inferEnvCtxActive env f) hRes
          exact ⟨.typing_sub (.typing_mem body hBodySc)
            (.sub_mem (left := ⟨semRt, uncaptured body, body⟩) (right := ⟨.empty, uncaptured body', body'⟩) hDn hUp),
            .empty, .empty, .member hBody'Sc hBody'Sc⟩
        | .fn input body =>
          obtain ⟨input', hResIn, hRest⟩ := andThenSome hInf
          obtain ⟨output, hInfBody, hRestOut⟩ := andThenSome hRest
          obtain ⟨output', hQOut, rfl⟩ := mapOptionSome hRestOut
          unfold resolveType at hResIn
          have hInUp := quoteTypeImportsSound (k + 1) (inferDstOk (dstRt := .empty) env (λ _ _ _ => rfl)) (inferImpOk env) hResIn true
          have hInDn := quoteTypeImportsSound (k + 1) (inferDstOk (dstRt := .empty) env (λ _ _ _ => rfl)) (inferImpOk env) hResIn false
          have hInSc := quoteTypeInputScoped (λ _ _ hB => inferEnvActive env hB) hResIn
          have hIn'Sc := quoteTypeOutputScoped (k + 1) (λ _ _ f => inferEnvCtxActive env f) hResIn
          have hNotOld : bindings.types (n + 1) = none := by
            cases hOld : bindings.types (n + 1) with
            | none => rfl
            | some e => have hLe := (env.keysBounded (n + 1) e hOld).1; omega
          have hSemNone : semCtx (n + 1) = none := by
            have hM := env.runtimeMatch (n + 1)
            rw [hNotOld] at hM
            exact hM.2
          let entries := bindings.set (n + 1) (uncaptured input')
          let semRt' := semRt.without (n + 1)
          let semCtx' := semCtx.set (n + 1) (.closure semRt (uncaptured input))
          have hWeaken : ∀ (i : Nat) (e : SemTyp) (_f : semCtx i = some e), semCtx' i = some e :=
            λ _ _ f => natBindingsSetWeaken hSemNone f
          have env' : inferEnvOk entries semRt' semCtx' (n + 1) := by
            refine ⟨?_, ?_⟩
            · intro index e found
              by_cases same : n + 1 = index
              · subst index
                cases Option.some.inj (by simpa only [entries, CompilerBindings.set, NatBindings.get, ↓reduceIte] using found)
                exact ⟨Nat.le_refl _, by rw [uncaptured, CompilerTyp.scopeIndex, CompilerTyp.bindingIndex]; omega, .empty⟩
              · have hOld : bindings.types index = some e := by
                  simpa only [entries, CompilerBindings.set, NatBindings.get, ite_eq_right same] using found
                obtain ⟨hLe, hSc, hEx⟩ := env.keysBounded index e hOld
                exact ⟨Nat.le_succ_of_le hLe, Nat.le_succ_of_le hSc, hEx⟩
            · intro index
              by_cases same : n + 1 = index
              · subst index
                simp only [entries, CompilerBindings.set, NatBindings.get, ↓reduceIte]
                refine ⟨by rw [natBindingsWithoutGet]; simp, .closure semRt (uncaptured input),
                  by simp [semCtx', NatBindings.get], subWeaken hInUp hWeaken, subWeaken hInDn hWeaken⟩
              · simp only [entries, CompilerBindings.set, NatBindings.get, ite_eq_right same]
                have hM := env.runtimeMatch index
                have hRtEq : semRt' index = semRt index := by
                  rw [natBindingsWithoutGet, ite_eq_right (Ne.symm same)]
                cases hC : bindings.types index with
                | none =>
                  rw [hC] at hM
                  exact ⟨hRtEq.trans hM.1, by simp [semCtx', NatBindings.get, ite_eq_right same, hM.2]⟩
                | some e =>
                  rw [hC] at hM
                  obtain ⟨hNoRt, sem, hSem, hSub1, hSub2⟩ := hM
                  exact ⟨hRtEq.trans hNoRt, sem, hWeaken index sem hSem, subWeaken hSub1 hWeaken, subWeaken hSub2 hWeaken⟩
          obtain ⟨hBodyTyped, outEx, _⟩ := ih k (Nat.lt_succ_self k) env' hInfBody
          have hOutRaw := inferRawStrip env' outEx
          have hOutQuote : Sub semCtx'
              (stripped (ambientScope (inferSemNames entries.types) (n + 1)) true output)
              (.closure semRt' (uncaptured output')) := by
            rcases output with ⟨oN, oVal, oCap⟩
            exact quoteTypeNoneSound (k + 1) (inferDstOk env' (λ _ _ f => inferEnvNoRt env' f))
              (quoteSrcOkExact (inferCtxOk env') outEx) hQOut true (.inl rfl)
          have hOut'Sc : typScoped (λ index => index = n + 1 ∨ closureActive .empty semCtx .empty index) output' :=
            quoteTypeOutputScoped (k + 1) (λ idx entry found => by
              by_cases same : n + 1 = idx
              · exact .inl same.symm
              · have hOld : bindings.types idx = some entry := by
                  simpa only [entries, CompilerBindings.set, NatBindings.get, ite_eq_right same] using found
                exact .inr (inferEnvCtxActive env hOld)) hQOut
          have hOutSc : typScoped (λ index => index = n + 1 ∨ closureActive semRt semCtx .empty index) output' :=
            typScopedMono (λ _ h => h.imp id (λ hC => .inr (by simpa [closureActive, NatBindings.get] using hC))) hOut'Sc
          have hFnRaw : HasType semRt semCtx (Val.asTrm (.fn input body))
              (.closure semRt (uncaptured (.TFn input (.mk (λ _ => output'))))) :=
            .typing_fn hInSc hOutSc (.typing_sub hBodyTyped (.sub_trans hOutRaw hOutQuote))
          have hFnSub : Sub semCtx (.closure semRt (uncaptured (.TFn input (.mk (λ _ => output')))))
              (.closure .empty (uncaptured (.TFn input' (.mk (λ _ => output'))))) := by
            refine .sub_all (left := ⟨semRt, uncaptured input, .mk (λ _ => output')⟩)
              (right := ⟨.empty, uncaptured input', .mk (λ _ => output')⟩)
              (bindingKeys semCtx ++ bindingKeys semRt) hInDn (λ freshSem hAvail hSemRtFresh _ => ?_)
            have hAbsent : semCtx freshSem = none := bindingKeysNone (λ h => hAvail (List.mem_append_left _ h))
            have dstRtSem := inferDstOkFresh env input' (λ _ _ f => inferEnvNoRt env f) hAbsent hSemRtFresh
            have dstRtEmp := inferDstOkFresh (dstRt := .empty) env input' (λ _ _ _ => rfl) hAbsent rfl
            rcases output with ⟨oN, oVal, oCap⟩
            have hDn := quoteTypeNoneSound (k + 1) dstRtSem (quoteSrcOkExact dstRtSem.ok outEx) hQOut false (.inl rfl)
            have hUp := quoteTypeNoneSound (k + 1) dstRtEmp (quoteSrcOkExact dstRtEmp.ok outEx) hQOut true (.inl rfl)
            have hMid := strippedWiden dstRtEmp.ok ⟨oN, oVal, oCap⟩
            exact .sub_trans hDn (.sub_trans hMid hUp)
          exact ⟨.typing_sub hFnRaw hFnSub, .empty, .empty, .fn hIn'Sc hOut'Sc⟩
        | .fnPrimitive output op =>
          obtain ⟨output', hResOut, rfl⟩ := mapOptionSome hInf
          unfold resolveType at hResOut
          have hPrimOutSc : typScoped (λ index => index = n + 1 ∨ closureActive semRt semCtx .empty index)
              (output.apply .only) :=
            quoteTypeInputScoped (λ idx _ hB => by
              by_cases same : n + 1 = idx
              · exact .inl same.symm
              · refine .inr (inferEnvActive env ?_)
                rcases hB with hC | hR
                · left
                  rw [captureAliasesGet] at hC ⊢
                  simpa only [CompilerBindings.set, NatBindings.get, ite_eq_right same] using hC
                · exact .inr hR) hResOut
          have hPrimOut'Sc : typScoped (λ index => index = n + 1 ∨ closureActive .empty semCtx .empty index) output' :=
            quoteTypeOutputScoped (k + 1) (λ idx entry found => by
              by_cases same : n + 1 = idx
              · exact .inl same.symm
              · have hOld : bindings.types idx = some entry := by
                  simpa only [CompilerBindings.set, NatBindings.get, ite_eq_right same] using found
                exact .inr (inferEnvCtxActive env hOld)) hResOut
          have hPrimSub : Sub semCtx (.closure semRt (uncaptured (.TFn .TLit output)))
              (.closure .empty (uncaptured (.TFn .TLit (.mk (λ _ => output'))))) := by
            refine .sub_all (left := ⟨semRt, uncaptured .TLit, output⟩)
              (right := ⟨.empty, uncaptured .TLit, .mk (λ _ => output')⟩)
              (bindingKeys semCtx ++ bindingKeys semRt) .sub_lit (λ freshSem hAvail hSemRtFresh _ => ?_)
            have hAbsent : semCtx freshSem = none := bindingKeysNone (λ h => hAvail (List.mem_append_left _ h))
            have dstFresh := inferDstOkFresh (dstRt := .empty) env (.TLit : Typ n) (λ _ _ _ => rfl) hAbsent rfl
            have impFresh : quoteImpOk (withSlot (inferSemNames bindings.types) (n + 1) freshSem)
                semRt bindings.runtime (n + 1)
                (captureAliases (bindings.types.set (n + 1) (uncaptured (.TLit : Typ n))))
                ((.empty : NatBindings _).set (n + 1) (CompilerTyp.memberAlias freshSem)) := by
              refine ⟨λ index _ => ?_⟩
              rw [captureAliasesGet]
              by_cases same : n + 1 = index
              · subst index
                simp only [NatBindings.get, ↓reduceIte]
                exact ⟨n + 1, freshSem, rfl, by simp [withSlot], some freshSem, rfl, rfl, hSemRtFresh⟩
              · simp only [NatBindings.get, ite_eq_right same]
                have hM := env.runtimeMatch index
                cases hC : bindings.types index with
                | none =>
                  rw [hC] at hM
                  exact ⟨trivial, hM.1⟩
                | some e =>
                  rw [hC] at hM
                  exact ⟨index, index, rfl, by simp [withSlot, ite_eq_right (Ne.symm same), inferSemNames, hC],
                    none, rfl, rfl, hM.1⟩
            exact quoteTypeImportsSound (k + 1) dstFresh impFresh hResOut true
          exact ⟨.typing_sub (.typing_primitive output op hPrimOutSc) hPrimSub, .empty, .empty, .fn .lit hPrimOut'Sc⟩
      | .pure (.ref carrier under) =>
        obtain ⟨foundTyp, hFound, hRest⟩ := andThenSome hInf
        obtain ⟨qTyp, hQ, rfl⟩ := mapOptionSome hRest
        have hTypedFound : HasType semRt semCtx (.pure (.ref carrier under)) (.closure .empty foundTyp) ∧
            exactCaptures foundTyp := by
          dsimp only [CompilerBindings.get, NatBindings.get] at hFound
          have hM := env.runtimeMatch under.sourceIndex.down
          cases hC : bindings.types under.sourceIndex.down with
          | some entry =>
            rw [hC] at hFound hM
            dsimp only at hFound hM
            cases Option.some.inj (Rec.Outcome.yield.inj hFound)
            obtain ⟨hNoRt, sem, hSem, hSub, _⟩ := hM
            exact ⟨.typing_sub (.typing_var hNoRt hSem) hSub, (env.keysBounded _ foundTyp hC).2.2⟩
          | none =>
            rw [hC] at hFound hM
            dsimp only at hFound hM
            cases hR : bindings.runtime under.sourceIndex.down with
            | none => rw [hR] at hFound; cases hFound
            | some value =>
              rw [hR] at hFound
              have hRtFound : semRt under.sourceIndex.down = some value := hM.1.trans hR
              have envVal : inferEnvOk value.captured value.captured .empty value.n :=
                ⟨(λ _ _ f => by cases f), λ _ => ⟨rfl, rfl⟩⟩
              obtain ⟨hValTyped, hValEx, hValSc⟩ := ih k (Nat.lt_succ_self k) envVal hFound
              exact ⟨.typing_runtime hRtFound hValTyped hValSc, hValEx⟩
        obtain ⟨hBase, hFoundEx⟩ := hTypedFound
        have hApprox := inferRawStrip env hFoundEx
        rcases foundTyp with ⟨fN, fVal, fCap⟩
        have hQSub := quoteTypeNoneSound (k + 1) (inferDstOk (dstRt := .empty) env (λ _ _ _ => rfl))
          (quoteSrcOkExact (inferCtxOk env) hFoundEx) hQ true (.inl rfl)
        have hQSc := quoteTypeOutputScoped (k + 1) (λ _ _ f => inferEnvCtxActive env f) hQ
        exact ⟨.typing_sub hBase (.sub_trans hApprox hQSub), .empty, .empty, hQSc⟩
      | .apply fn arg =>
        obtain ⟨fnType, hInfFn, hRest1⟩ := andThenSome hInf
        obtain ⟨argType, hInfArg, hRest2⟩ := andThenSome hRest1
        obtain ⟨resTyp, hApp, rfl⟩ := mapOptionSome hRest2
        obtain ⟨hFnTyped, fnEx, _⟩ := ih k (Nat.lt_succ_self k) env hInfFn
        obtain ⟨hArgTyped, argEx, _⟩ := ih k (Nat.lt_succ_self k) env hInfArg
        obtain ⟨hCallOrBot, hResSc⟩ := inferApplyCallsSound env argEx k fnEx (allKeysInCtxSelf _) hApp
        rcases hCallOrBot with hBot | ⟨resSem, hCall, hSubRes⟩
        · obtain ⟨attempt, hAtt⟩ := subtypeAttempt hBot
          have hSubBot := (subtypeWithSound attempt).subtypeWith (inferCtxOk env) argEx
            (right := ⟨n, .TBot, .empty⟩) .empty (allKeysInCtxSelf _) (allKeysInCtxSelf _) hAtt
          have hArgBot : Sub semCtx (.closure .empty argType) (.closure semRt (uncaptured (.TBot : Typ n))) := by
            have hMid : Sub semCtx (stripped (ambientScope (inferSemNames bindings.types) n) false ⟨n, .TBot, .empty⟩)
                (.closure semRt (uncaptured (.TBot : Typ n))) := by
              dsimp only [ambientScope, stripped, aliasCaptures]
              rw [stripTyp]
              exact .sub_bot _
            exact .sub_trans (inferRawStrip env argEx) (.sub_trans hSubBot hMid)
          exact ⟨.typing_sub (.typing_app_bot hFnTyped (.typing_sub hArgTyped hArgBot)) (.sub_bot _),
            .empty, .empty, hResSc⟩
        · exact ⟨.typing_sub (.typing_app hFnTyped hArgTyped (.narrow (inferRawStrip env fnEx) hCall)) hSubRes,
            .empty, .empty, hResSc⟩

/-- Inference using runtime imports starts with an empty hypothetical context. -/
theorem inferSound {self : Trm n} (inferred : self.infer cap fuel = .yield (some typ)) :
    HasType cap .empty self (.closure .empty typ) := by
  have env0 : inferEnvOk cap cap .empty n :=
    ⟨(λ _ _ f => by cases f), λ _ => ⟨rfl, rfl⟩⟩
  exact (inferGeneralSound fuel env0 inferred).1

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
      | 0 => .unit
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
  | .pure _ => .unit
  | .apply _ _ => .unit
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
    exact .inl (ih closed depth shape accepted)
  case sub_or22 =>
    intro _context _left _first _second _sub ih closed depth shape accepted
    exact .inr (ih closed depth shape accepted)
  case sub_or1 =>
    intro _context _first _second _right _fromFirst _fromSecond firstIH secondIH closed depth shape accepted
    exact accepted.elim (firstIH closed depth shape) (secondIH closed depth shape)
  case sub_or_elim =>
    intro _context _left _first _second _closed _depth _shape accepted
    exact accepted.2.elim (λ first => .inl ⟨accepted.1, first⟩) (λ second => .inr ⟨accepted.1, second⟩)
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
  case sub_refl_sel_val =>
    intro _context _leftRuntime _rightRuntime _leftN _rightN _leftCaptured _rightCaptured left _right
      leftNotMem _rightNotMem _closed _depth _shape accepted
    cases left with
    | onlyTypeDef body => exact absurd rfl (leftNotMem body)
    | _ => cases accepted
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
    intro _context _leftIndex _rightIndex _left _right _value leftFound rightFound _closed
    exact (runtimeShapeFound leftFound).trans (runtimeShapeFound rightFound).symm
  case unbound =>
    intro _context index left right leftUnbound rightUnbound _noContext _closed
    rw [runtimeShapes, bindingShapesLookup, leftUnbound, runtimeShapes, bindingShapesLookup, rightUnbound]
  case has_mem =>
    intro _context _runtime _index _captured _body _closed
    exact exactMemberDenotes _
  case has_cap =>
    intro _context runtime _n _m captured _captured' _index _source _carrier under _typ slot _exact found _closed
    change satisfies (closureShapes runtime captured under.sourceIndex.down) _
    rw [slot, closureShapes, bindingShapesLookup, found]
    exact exactMemberDenotes _
  case has_runtime =>
    intro _context runtime _n captured _index value _typ _source _carrier under slot unshadowed found _typed _cl ih _closed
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
  | fn input' body => exact .inl ⟨input', body, rfl⟩
  | fnPrimitive output' op => exact .inr ⟨output', op, rfl⟩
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
  (∀ {typ}, (typed : HasType bindings .empty self typ) → HasType value.captured .empty value.value.asTrm typ) ∧
  (∀ {source : Parameters} {carrier} {under : source.Under (SerialParams n)}
    (_isRef : self = .pure (.ref carrier under)), bindings under.sourceIndex.down = some value)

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
    refine ⟨λ refTyped => ?_, λ h => ?_⟩
    · obtain ⟨_, present, valueTyped⟩ := typingParts refTyped rfl
      cases Option.some.inj (lookup.symm.trans present)
      exact valueTyped
    · cases Pre.AST.pure.inj h
      exact lookup

private theorem applyParts (typed : hasSomeType (.apply fn arg) bindings) :
    hasSomeType fn bindings ∧ hasSomeType arg bindings := by
  obtain ⟨_, typed⟩ := typed
  exact typingParts typed rfl

/-- A lexical selection reaches a runtime slot directly or through an exact reference alias. -/
private def reachesSlot (captures : NatBindings CompilerTyp) (index slot : Nat) : Prop :=
  (captures index = none ∧ index = slot) ∨ captures index = some (CompilerTyp.memberAlias slot)

/-- Two scopes resolve a lexical selection to the same binding or to equivalent captured members. -/
private inductive slotAgreement (leftRuntime rightRuntime : ExeBindings)
    (leftCaptures rightCaptures : NatBindings CompilerTyp) (index : Nat) : Prop where
  | runtime {leftSlot rightSlot}
      (left : reachesSlot leftCaptures index leftSlot) (right : reachesSlot rightCaptures index rightSlot)
      (same : ∀ (context : NatBindings SemTyp), SameBinding context leftSlot rightSlot leftRuntime rightRuntime)
  | member {leftN rightN leftInner rightInner leftBody rightBody}
      (left : leftCaptures index = some ⟨leftN, .TOnlyMember leftBody leftBody, leftInner⟩)
      (right : rightCaptures index = some ⟨rightN, .TOnlyMember rightBody rightBody, rightInner⟩)
      (leftExact : ExactCapturesBindings leftInner) (rightExact : ExactCapturesBindings rightInner)
      (same : ∀ (context : NatBindings SemTyp) (up : Bool),
        directed up context (.closure leftRuntime ⟨leftN, leftBody, leftInner⟩)
          (.closure rightRuntime ⟨rightN, rightBody, rightInner⟩))

/-- Equal runtime lookups support selection reflexivity in any hypothetical context. -/
private theorem sameBindingAt {leftRuntime rightRuntime index}
    (same : leftRuntime index = rightRuntime index) (context : NatBindings SemTyp) :
    SameBinding context index index leftRuntime rightRuntime := by
  cases found : rightRuntime index with
  | none =>
    cases bound : context index with
    | none => exact .unbound (same.trans found) found bound
    | some _ => exact .hypothetical (same.trans found) found bound
  | some _ => exact .runtime (same.trans found) found

/-- Selection bounds connect a reference to the runtime slot reached through its exact alias. -/
private theorem reachedSelection {context runtime captures slot} {source : Parameters} {carrier}
    {under : source.Under (SerialParams n)} (reach : reachesSlot captures under.sourceIndex.down slot) :
    let original := selection ⟨runtime, n, .ref carrier under, captures⟩
    let resolved := selection ⟨runtime, slot, .ref (P' := SerialParams slot) .only .same, .empty⟩
    Sub context original resolved ∧ Sub context resolved original := by
  rcases reach with ⟨missing, rfl⟩ | alias
  · exact ⟨.sub_refl_sel rfl rfl missing rfl (sameBindingAt rfl context),
      .sub_refl_sel rfl rfl rfl missing (sameBindingAt rfl context)⟩
  · let selected : Typ slot := .TOnlySelection (.ref (P' := SerialParams slot) .only .same)
    let member : MemberType := ⟨runtime, uncaptured selected, selected⟩
    have has : Has context ⟨runtime, n, .ref carrier under, captures⟩ member.asType := .has_cap rfl .empty alias
    exact ⟨.sub_sel1 has, .sub_sel2 has⟩

/-- A slot agreement transports a selection between the two closure environments. -/
private theorem agreedSelection {context leftRuntime rightRuntime leftCaptures rightCaptures}
    {source : Parameters} {carrier} {under : source.Under (SerialParams n)}
    (agree : slotAgreement leftRuntime rightRuntime leftCaptures rightCaptures under.sourceIndex.down) (up : Bool) :
    directed up context (selection ⟨leftRuntime, n, .ref carrier under, leftCaptures⟩)
      (selection ⟨rightRuntime, n, .ref carrier under, rightCaptures⟩) := by
  cases agree with
  | @runtime leftSlot rightSlot left right same =>
    have leftBounds := reachedSelection (context := context) (runtime := leftRuntime) (carrier := carrier) (under := under) left
    have rightBounds := reachedSelection (context := context) (runtime := rightRuntime) (carrier := carrier) (under := under) right
    cases up
    · have swapped := same context
      have reversed : SameBinding context rightSlot leftSlot rightRuntime leftRuntime := by
        cases swapped with
        | hypothetical left right found => exact .hypothetical right left found
        | runtime left right => exact .runtime right left
        | unbound left right found => exact .unbound right left found
      exact .sub_trans rightBounds.1 (.sub_trans (.sub_refl_sel (source := SerialParams rightSlot)
        (source' := SerialParams leftSlot) (carrier := .only) (carrier' := .only) (under := .same) (under' := .same)
        rfl rfl rfl rfl reversed) leftBounds.2)
    · exact .sub_trans leftBounds.1 (.sub_trans (.sub_refl_sel (source := SerialParams leftSlot)
        (source' := SerialParams rightSlot) (carrier := .only) (carrier' := .only) (under := .same) (under' := .same)
        rfl rfl rfl rfl (same context)) rightBounds.2)
  | @member leftN rightN leftInner rightInner leftBody rightBody left right leftExact rightExact same =>
    have leftHas : Has context ⟨leftRuntime, n, .ref carrier under, leftCaptures⟩
        (MemberType.asType ⟨leftRuntime, ⟨leftN, leftBody, leftInner⟩, leftBody⟩) := .has_cap rfl leftExact left
    have rightHas : Has context ⟨rightRuntime, n, .ref carrier under, rightCaptures⟩
        (MemberType.asType ⟨rightRuntime, ⟨rightN, rightBody, rightInner⟩, rightBody⟩) := .has_cap rfl rightExact right
    cases up
    · exact .sub_trans (.sub_sel1 rightHas) (.sub_trans (same context false) (.sub_sel2 leftHas))
    · exact .sub_trans (.sub_sel1 leftHas) (.sub_trans (same context true) (.sub_sel2 rightHas))

/-- Opening paired function outputs installs an agreement at the parameter and retains every other agreement. -/
private theorem slotAgreementOpen {leftRuntime rightRuntime leftCaptures rightCaptures index binder fresh}
    (leftFresh : leftRuntime fresh = none) (rightFresh : rightRuntime fresh = none)
    (old : index = binder ∨ slotAgreement leftRuntime rightRuntime leftCaptures rightCaptures index) :
    slotAgreement leftRuntime rightRuntime (leftCaptures.set binder (CompilerTyp.memberAlias fresh))
      (rightCaptures.set binder (CompilerTyp.memberAlias fresh)) index := by
  by_cases same : binder = index
  · subst index
    exact .runtime (.inr (by simp [NatBindings.get])) (.inr (by simp [NatBindings.get]))
      (sameBindingAt (leftFresh.trans rightFresh.symm))
  · obtain agree := old.resolve_left (Ne.symm same)
    cases agree with
    | runtime left right bound =>
      exact .runtime (by simpa only [reachesSlot, NatBindings.get, ite_eq_right same] using left)
        (by simpa only [reachesSlot, NatBindings.get, ite_eq_right same] using right) bound
    | member left right leftExact rightExact bound =>
      exact .member (by simpa only [NatBindings.get, ite_eq_right same] using left)
        (by simpa only [NatBindings.get, ite_eq_right same] using right) leftExact rightExact bound

/-- A scoped type can be moved between closure environments that agree on all its free selections. -/
private theorem subScopedClosure {active} {node} (inScope : typScoped active node)
    {context leftRuntime rightRuntime leftCaptures rightCaptures}
    (agree : ∀ (index : Nat) (_allowed : active index),
      slotAgreement leftRuntime rightRuntime leftCaptures rightCaptures index) (up : Bool) :
    directed up context (.closure leftRuntime ⟨n, node, leftCaptures⟩)
      (.closure rightRuntime ⟨n, node, rightCaptures⟩) := by
  induction inScope generalizing context leftCaptures rightCaptures up with
  | top => cases up <;> exact .sub_top _
  | bot => cases up <;> exact .sub_bot _
  | lit => cases up <;> exact .sub_lit
  | and _ _ left right => exact directedAndRt (left agree up) (right agree up)
  | or _ _ left right => exact directedOrRt (left agree up) (right agree up)
  | @member _ level lo hi _ _ lower upper =>
    let left : MemberType := ⟨leftRuntime, ⟨level, lo, leftCaptures⟩, hi⟩
    let right : MemberType := ⟨rightRuntime, ⟨level, lo, rightCaptures⟩, hi⟩
    cases up
    · exact .sub_mem (left := right) (right := left) (lower agree true) (upper agree false)
    · exact .sub_mem (left := left) (right := right) (lower agree false) (upper agree true)
  | @fn _ level domain codomain _ _ input output =>
    let left : FunctionType := ⟨leftRuntime, ⟨level, domain, leftCaptures⟩, codomain⟩
    let right : FunctionType := ⟨rightRuntime, ⟨level, domain, rightCaptures⟩, codomain⟩
    cases up
    · exact .sub_all (left := right) (right := left) [] (input agree true) (λ _ _ rightFresh leftFresh =>
        output (λ _ allowed => slotAgreementOpen leftFresh rightFresh (allowed.imp_right (agree _))) false)
    · exact .sub_all (left := left) (right := right) [] (input agree false) (λ _ _ leftFresh rightFresh =>
        output (λ _ allowed => slotAgreementOpen leftFresh rightFresh (allowed.imp_right (agree _))) true)
  | @selDef _ level selected _ body =>
    let left : MemberType := ⟨leftRuntime, ⟨level, selected, leftCaptures⟩, selected⟩
    let right : MemberType := ⟨rightRuntime, ⟨level, selected, rightCaptures⟩, selected⟩
    cases up
    · exact .sub_trans (.sub_sel1 (member := right) (.has_mem _))
        (.sub_trans (body agree false) (.sub_sel2 (member := left) (.has_mem _)))
    · exact .sub_trans (.sub_sel1 (member := left) (.has_mem _))
        (.sub_trans (body agree true) (.sub_sel2 (member := right) (.has_mem _)))
  | selRef allowed => exact agreedSelection (agree _ allowed) up

/-- Scoped compiler captures contain only exact members throughout their nested environments. -/
private theorem capScopedExact {runtime context captures} (inScope : capScoped runtime context captures) :
    ExactCapturesBindings captures := by
  induction inScope with
  | empty => exact .empty
  | set _ _ _ previous entry => exact .set previous entry

/-- A runtime extension preserves the interpretation of every active slot in a closed environment. -/
private theorem closedSlotAgreement {leftRuntime rightRuntime captures}
    (inScope : capScoped leftRuntime .empty captures)
    (preserved : ∀ (index : Nat) (value : ExeVal) (_found : leftRuntime index = some value),
      rightRuntime index = some value) :
    ∀ (index : Nat) (_active : closureActive leftRuntime .empty captures index),
      slotAgreement leftRuntime rightRuntime captures captures index := by
  induction inScope with
  | empty =>
    intro index active
    obtain ⟨value, found⟩ : ∃ value, leftRuntime index = some value := by
      cases found : leftRuntime index with
      | none => simp [closureActive, NatBindings.get, found] at active
      | some value => exact ⟨value, rfl⟩
    exact .runtime (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩)
      (λ _ => .runtime found (preserved index value found))
  | @set previous key depth inner body _ innerScope bodyScope previousAgreement innerAgreement =>
    intro index active
    by_cases same : key = index
    · subst index
      exact .member (by simp [NatBindings.get]) (by simp [NatBindings.get])
        (capScopedExact innerScope) (capScopedExact innerScope)
        (λ _ up => subScopedClosure bodyScope innerAgreement up)
    · have agree := previousAgreement index (by simpa only [closureActive, NatBindings.get, ite_eq_right same] using active)
      cases agree with
      | runtime left right bound =>
        exact .runtime (by simpa only [reachesSlot, NatBindings.get, ite_eq_right same] using left)
          (by simpa only [reachesSlot, NatBindings.get, ite_eq_right same] using right) bound
      | member left right leftExact rightExact bound =>
        exact .member (by simpa only [NatBindings.get, ite_eq_right same] using left)
          (by simpa only [NatBindings.get, ite_eq_right same] using right) leftExact rightExact bound

/-- A closed semantic type keeps both subtyping directions when its runtime bindings are retained. -/
private theorem subClosedRt {leftRuntime rightRuntime compiled context}
    (closed : semScoped .empty (.closure leftRuntime compiled))
    (preserved : ∀ (index : Nat) (value : ExeVal) (_found : leftRuntime index = some value),
      rightRuntime index = some value) (up : Bool) :
      directed up context (.closure leftRuntime compiled) (.closure rightRuntime compiled) := by
  cases compiled
  exact subScopedClosure closed.2 (closedSlotAgreement closed.1 preserved) up

/-- Filling a lexical slot preserves existing bindings, including bindings in captured environments. -/
private def fillRuntime (key : Nat) (argument : ExeVal) (runtime : ExeBindings) : ExeBindings :=
  match runtime key with
  | none => runtime.set key argument
  | some _ => runtime

/-- A filled lexical slot resolves to the argument unless it already had a resident value. -/
private theorem fillRuntimeGet (key : Nat) (argument : ExeVal) (runtime : ExeBindings) (index : Nat) :
    fillRuntime key argument runtime index =
      if index = key then (runtime index).or (some argument) else runtime index := by
  by_cases same : index = key
  · subst index
    cases found : runtime key <;> simp [fillRuntime, NatBindings.get, found]
  · cases found : runtime key <;> simp [fillRuntime, NatBindings.get, same, Ne.symm same, found]

/-- Recognize the ambient keys potentially used by a captured type, counting exact aliases at their target. -/
private def capturesUseSlot (key : Nat) (captures : NatBindings CompilerTyp) : Prop :=
  match captures with
  | .empty => False
  | .set previous _ entry =>
    capturesUseSlot key previous ∨
      (entry = CompilerTyp.memberAlias entry.n ∧ key = entry.n) ∨
      (entry ≠ CompilerTyp.memberAlias entry.n ∧
        ((key ≤ entry.n ∧ entry.captured key = none) ∨ capturesUseSlot key entry.captured))
termination_by sizeOf captures
decreasing_by
  · simp +arith
  · cases entry
    simp +arith

/-- A closure can observe an ambient key in its own syntax range or in a nested captured type. -/
private def usesAmbientSlot (key : Nat) (compiled : CompilerTyp) : Prop :=
  (key ≤ compiled.n ∧ compiled.captured key = none) ∨ capturesUseSlot key compiled.captured

/-- An alias for a different ambient key neither introduces nor hides a dependency on the substituted key. -/
private theorem usesAmbientSlotOpen {key alias} (different : alias ≠ key) (callee : FunctionType) :
    usesAmbientSlot key
      (CompilerTyp.instantiate ⟨callee.input.n + 1, callee.output.apply .only, callee.input.captured⟩
        (CompilerTyp.memberAlias alias)) ↔ usesAmbientSlot key callee.input := by
  simp only [usesAmbientSlot, CompilerTyp.instantiate, capturesUseSlot]
  have aliasLvl : (CompilerTyp.memberAlias alias).n = alias := rfl
  rw [aliasLvl]
  simp only [ne_eq, true_and, not_true_eq_false, false_and, or_false,
    NatBindings.get]
  by_cases localKey : callee.input.n + 1 = key
  · have above : ¬ key ≤ callee.input.n := by omega
    simp [localKey, above, Ne.symm different]
  · have sameRange : (key ≤ callee.input.n + 1) ↔ (key ≤ callee.input.n) := by omega
    simp [localKey, sameRange, Ne.symm different]

/-- Finite semantic scope bounds let substitution leave a result type unchanged at a fresh key. -/
private theorem capturesUseSlotBound {captures key} (used : capturesUseSlot key captures) :
    key ≤ CompilerTyp.bindingIndex captures := by
  induction hSize : sizeOf captures using Nat.strongRecOn generalizing captures with
  | ind size smaller =>
    cases captures with
    | empty => simp [capturesUseSlot] at used
    | set previous index entry =>
      rw [capturesUseSlot] at used
      rcases entry with ⟨level, value, inner⟩
      rw [CompilerTyp.bindingIndex, CompilerTyp.scopeIndex]
      dsimp only at used
      rcases used with used | ⟨_, rfl⟩ | ⟨_, ⟨bounded, _⟩ | used⟩
      · have bounded := smaller _ (by rw [← hSize]; simp +arith) used rfl
        omega
      · omega
      · omega
      · have bounded := smaller _ (by rw [← hSize]; simp +arith) used rfl
        omega

/-- A type whose scope index lies strictly below `key` does not use `key` as an ambient slot. -/
private theorem notUsesAmbientSlotOfLt {key compiled} (above : CompilerTyp.scopeIndex compiled < key) :
    ¬ usesAmbientSlot key compiled := by
  rcases compiled with ⟨level, value, captures⟩
  rw [CompilerTyp.scopeIndex] at above
  obtain ⟨ltLevel, ltCap⟩ := Nat.max_lt.mp above
  rintro (⟨bounded, _⟩ | used)
  · exact Nat.not_le.mpr ltLevel bounded
  · exact Nat.not_le.mpr ltCap (capturesUseSlotBound used)

/-- Any syntax type transports between closure environments that agree on every slot up to its level. -/
private theorem subClosureByAgreement {context leftRuntime rightRuntime leftCaptures rightCaptures}
    (node : Typ n)
    (agree : ∀ (index : Nat) (_inScope : index ≤ n),
      slotAgreement leftRuntime rightRuntime leftCaptures rightCaptures index) (up : Bool) :
    directed up context (.closure leftRuntime ⟨n, node, leftCaptures⟩)
      (.closure rightRuntime ⟨n, node, rightCaptures⟩) := by
  induction hDepth : stripDepth node (λ _ => .only) using Nat.strongRecOn generalizing n context leftCaptures rightCaptures up with
  | ind depth ih =>
    match node with
    | .TTop => cases up <;> exact .sub_top _
    | .TBot => cases up <;> exact .sub_bot _
    | .TLit => cases up <;> exact .sub_lit
    | .TAnd left right =>
      have lSub := ih (stripDepth left (λ _ => .only)) (by rw [← hDepth]; simp only [stripDepth]; omega)
        (context := context) left agree up rfl
      have rSub := ih (stripDepth right (λ _ => .only)) (by rw [← hDepth]; simp only [stripDepth]; omega)
        (context := context) right agree up rfl
      exact directedAndRt lSub rSub
    | .TOr left right =>
      have lSub := ih (stripDepth left (λ _ => .only)) (by rw [← hDepth]; simp only [stripDepth]; omega)
        (context := context) left agree up rfl
      have rSub := ih (stripDepth right (λ _ => .only)) (by rw [← hDepth]; simp only [stripDepth]; omega)
        (context := context) right agree up rfl
      exact directedOrRt lSub rSub
    | .TOnlyMember lower upper =>
      let leftMem : MemberType := ⟨leftRuntime, ⟨n, lower, leftCaptures⟩, upper⟩
      let rightMem : MemberType := ⟨rightRuntime, ⟨n, lower, rightCaptures⟩, upper⟩
      have lo := ih (stripDepth lower (λ _ => .only)) (by rw [← hDepth]; simp only [stripDepth]; omega)
        (context := context) lower agree (!up) rfl
      have hi := ih (stripDepth upper (λ _ => .only)) (by rw [← hDepth]; simp only [stripDepth]; omega)
        (context := context) upper agree up rfl
      cases up
      · exact .sub_mem (left := rightMem) (right := leftMem) lo hi
      · exact .sub_mem (left := leftMem) (right := rightMem) lo hi
    | .TFn input (.mk output) =>
      let leftFn : FunctionType := ⟨leftRuntime, ⟨n, input, leftCaptures⟩, .mk output⟩
      let rightFn : FunctionType := ⟨rightRuntime, ⟨n, input, rightCaptures⟩, .mk output⟩
      have inLt : stripDepth input (λ _ => .only) < depth := by
        rw [← hDepth]
        change stripDepth input (λ _ => .only) <
          max (stripDepth input (λ _ => .only)) (stripDepth (output .only) (λ _ => .only)) + 1
        omega
      have inSub := ih _ inLt (context := context) input agree (!up) rfl
      have outStep : ∀ (fresh : Nat) (nextCtx : NatBindings SemTyp)
          (_leftFresh : leftRuntime fresh = none) (_rightFresh : rightRuntime fresh = none),
          directed up nextCtx (leftFn.openOutput fresh) (rightFn.openOutput fresh) := by
        intro fresh nextCtx leftFresh rightFresh
        have outLt : stripDepth (output .only) (λ _ => .only) < depth := by
          rw [← hDepth]
          change stripDepth (output .only) (λ _ => .only) <
            max (stripDepth input (λ _ => .only)) (stripDepth (output .only) (λ _ => .only)) + 1
          omega
        refine ih _ outLt (context := nextCtx) (output .only) (λ index inScope => ?_) up rfl
        by_cases atBinder : index = n + 1
        · exact slotAgreementOpen leftFresh rightFresh (.inl atBinder)
        · exact slotAgreementOpen leftFresh rightFresh (.inr (agree index (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne inScope atBinder))))
      cases up
      · exact .sub_all (left := rightFn) (right := leftFn) [] inSub
          (λ fresh _ rightFresh leftFresh => outStep fresh _ leftFresh rightFresh)
      · exact .sub_all (left := leftFn) (right := rightFn) [] inSub
          (λ fresh _ leftFresh rightFresh => outStep fresh _ leftFresh rightFresh)
    | .TOnlySelection (.val (.onlyTypeDef body)) =>
      let leftMem : MemberType := ⟨leftRuntime, ⟨n, body, leftCaptures⟩, body⟩
      let rightMem : MemberType := ⟨rightRuntime, ⟨n, body, rightCaptures⟩, body⟩
      have bodySub := ih (stripDepth body (λ _ => .only)) (by rw [← hDepth]; simp only [stripDepth]; exact Nat.lt_succ_self _)
        (context := context) body agree up rfl
      cases up
      · exact .sub_trans (.sub_sel1 (member := rightMem) (.has_mem _))
          (.sub_trans bodySub (.sub_sel2 (member := leftMem) (.has_mem _)))
      · exact .sub_trans (.sub_sel1 (member := leftMem) (.has_mem _))
          (.sub_trans bodySub (.sub_sel2 (member := rightMem) (.has_mem _)))
    | .TOnlySelection (.val (.lit _))
    | .TOnlySelection (.val (.fn _ _))
    | .TOnlySelection (.val (.fnPrimitive _ _)) =>
      cases up <;> exact .sub_refl_sel_val (λ _ h => by cases h) (λ _ h => by cases h)
    | .TOnlySelection (.ref _ under) =>
      exact agreedSelection (agree under.sourceIndex.down (underIndexLe under rfl)) up

/-- Lift a slot agreement across a distinct capture insertion. -/
private theorem slotAgreementSetNe {leftRuntime rightRuntime leftCaptures rightCaptures key index leftEntry rightEntry}
    (different : key ≠ index) (agree : slotAgreement leftRuntime rightRuntime leftCaptures rightCaptures index) :
    slotAgreement leftRuntime rightRuntime (leftCaptures.set key leftEntry) (rightCaptures.set key rightEntry) index := by
  cases agree with
  | runtime left right bound =>
    exact .runtime (by simpa only [reachesSlot, NatBindings.get, ite_eq_right different] using left)
      (by simpa only [reachesSlot, NatBindings.get, ite_eq_right different] using right) bound
  | member left right leftExact rightExact bound =>
    exact .member (by simpa only [NatBindings.get, ite_eq_right different] using left)
      (by simpa only [NatBindings.get, ite_eq_right different] using right) leftExact rightExact bound

/-- Pointwise-equal runtimes yield slot agreement across any exact capture map. -/
private theorem exactRtExtAgreement {leftRuntime rightRuntime captures}
    (exact : ExactCapturesBindings captures)
    (sameRt : ∀ (index : Nat), leftRuntime index = rightRuntime index) (index : Nat) :
    slotAgreement leftRuntime rightRuntime captures captures index := by
  induction exact generalizing index with
  | empty => exact .runtime (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩) (sameBindingAt (sameRt index))
  | @set previous key depth inner body _ innerExact prevIH innerIH =>
    by_cases same : key = index
    · subst index
      exact .member (by simp [NatBindings.get]) (by simp [NatBindings.get]) innerExact innerExact
        (λ _ up => subClosureByAgreement body (λ i _ => innerIH i) up)
    · exact slotAgreementSetNe same (prevIH index)

/-- Any exact-capture closure is invariant under pointwise-equal runtime bindings. -/
private theorem subExactRtExt {context leftRuntime rightRuntime compiled}
    (exact : exactCaptures compiled)
    (sameRt : ∀ (index : Nat), leftRuntime index = rightRuntime index) (up : Bool) :
    directed up context (.closure leftRuntime compiled) (.closure rightRuntime compiled) := by
  rcases compiled with ⟨level, value, captures⟩
  exact subClosureByAgreement value (λ index _ => exactRtExtAgreement exact sameRt index) up

/-- Exact-capture closures that do not use `key` as an ambient slot are invariant under changing `key` in the runtime. -/
private theorem exactAvoidKeyAgreement {leftRuntime rightRuntime captures key}
    (exact : ExactCapturesBindings captures)
    (noKey : ¬ capturesUseSlot key captures)
    (sameOther : ∀ (index : Nat) (_different : index ≠ key), leftRuntime index = rightRuntime index)
    {index} (ok : (_absent : captures index = none) → index ≠ key) :
    slotAgreement leftRuntime rightRuntime captures captures index := by
  induction exact generalizing index with
  | empty => exact .runtime (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩) (sameBindingAt (sameOther index (ok rfl)))
  | @set previous entryKey depth inner body _ innerExact prevIH innerIH =>
    have noPrev : ¬ capturesUseSlot key previous := λ h => noKey (by rw [capturesUseSlot]; exact .inl h)
    by_cases same : entryKey = index
    · subst index
      by_cases isAlias : (⟨depth, .TOnlyMember body body, inner⟩ : CompilerTyp) = CompilerTyp.memberAlias depth
      · have diff : depth ≠ key := λ eq => noKey (by rw [capturesUseSlot]; exact .inr (.inl ⟨isAlias, eq.symm⟩))
        exact .runtime (.inr (by simp [NatBindings.get, isAlias])) (.inr (by simp [NatBindings.get, isAlias]))
          (sameBindingAt (sameOther depth diff))
      · have noSelf : ¬ (key ≤ depth ∧ inner key = none) :=
          λ h => noKey (by rw [capturesUseSlot]; exact .inr (.inr ⟨isAlias, .inl h⟩))
        have noInner : ¬ capturesUseSlot key inner :=
          λ h => noKey (by rw [capturesUseSlot]; exact .inr (.inr ⟨isAlias, .inr h⟩))
        refine .member (by simp [NatBindings.get]) (by simp [NatBindings.get]) innerExact innerExact
          (λ _ up => subClosureByAgreement body (λ i iLe => innerIH noInner (λ unshadowed eq => ?_)) up)
        subst i
        exact noSelf ⟨iLe, unshadowed⟩
    · exact slotAgreementSetNe same (prevIH noPrev (λ unshadowed => ok (by simpa [NatBindings.get, same] using unshadowed)))

/-- Changing an unused runtime slot preserves an exact-capture closure in both directions. -/
private theorem subExactAvoidKey {context leftRuntime rightRuntime compiled key}
    (exact : exactCaptures compiled) (unused : ¬ usesAmbientSlot key compiled)
    (sameOther : ∀ (index : Nat) (_different : index ≠ key), leftRuntime index = rightRuntime index) (up : Bool) :
    directed up context (.closure leftRuntime compiled) (.closure rightRuntime compiled) := by
  rcases compiled with ⟨level, value, captures⟩
  have noOwn : ¬ (key ≤ level ∧ captures key = none) := λ h => unused (.inl h)
  have noCaps : ¬ capturesUseSlot key captures := λ h => unused (.inr h)
  refine subClosureByAgreement value (λ index inScope =>
    exactAvoidKeyAgreement exact noCaps sameOther (λ unshadowed eq => ?_)) up
  subst index
  exact noOwn ⟨inScope, unshadowed⟩

/-- A capture map contains an exact reference alias targeting `key`. -/
private def capturesHaveAlias (key : Nat) (captures : NatBindings CompilerTyp) : Prop :=
  match captures with
  | .empty => False
  | .set previous _ entry => entry = CompilerTyp.memberAlias key ∨ capturesHaveAlias key previous

/-- A capture map uses `key` through some non-alias captured type. -/
private def capturesHaveNonAlias (key : Nat) (captures : NatBindings CompilerTyp) : Prop :=
  match captures with
  | .empty => False
  | .set previous _ entry =>
    capturesHaveNonAlias key previous ∨
      (entry ≠ CompilerTyp.memberAlias entry.n ∧
        ((key ≤ entry.n ∧ entry.captured key = none) ∨ capturesUseSlot key entry.captured))

/-- Every ambient use of `key` in captures comes either from `memberAlias key` or from a non-alias entry. -/
private theorem capturesUseSlotSplit {key captures} :
    capturesUseSlot key captures ↔ capturesHaveAlias key captures ∨ capturesHaveNonAlias key captures := by
  induction captures with
  | empty => simp [capturesUseSlot, capturesHaveAlias, capturesHaveNonAlias]
  | set previous _ entry ih =>
    simp only [capturesUseSlot, capturesHaveAlias, capturesHaveNonAlias, ih]
    constructor
    · rintro ((h | h) | ⟨hAlias, rfl⟩ | hNon)
      · exact .inl (.inr h)
      · exact .inr (.inl h)
      · exact .inl (.inl hAlias)
      · exact .inr (.inr hNon)
    · rintro ((rfl | h) | (h | h))
      · exact .inr (.inl ⟨rfl, rfl⟩)
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr (.inr h)

/-- Look up an entry in captures that avoids non-alias uses of `key` (or all uses of `key`). -/
private theorem capturesLookupNoNonAlias {captures index entry key}
    (found : captures index = some entry) (noNon : ¬ capturesHaveNonAlias key captures) :
    entry = CompilerTyp.memberAlias entry.n ∨ ¬ usesAmbientSlot key entry := by
  induction captures with
  | empty => cases found
  | set prev k' e' ih =>
    have noPrev : ¬ capturesHaveNonAlias key prev := λ h => noNon (.inl h)
    by_cases sameK : k' = index
    · subst sameK
      cases Option.some.inj (by simpa [NatBindings.get] using found)
      by_cases isAl : entry = CompilerTyp.memberAlias entry.n
      · exact .inl isAl
      · exact .inr (λ used => noNon (.inr ⟨isAl, used⟩))
    · exact ih (by simpa [NatBindings.get, sameK] using found) noPrev

/-- Look up an entry in captures that does not use `key` at all. -/
private theorem capturesLookupNoUse {captures index entry key}
    (found : captures index = some entry) (noUse : ¬ capturesUseSlot key captures) :
    (entry = CompilerTyp.memberAlias entry.n ∧ entry.n ≠ key) ∨ ¬ usesAmbientSlot key entry := by
  induction captures with
  | empty => cases found
  | set prev k' e' ih =>
    have noPrev : ¬ capturesUseSlot key prev := λ h => noUse (by rw [capturesUseSlot]; exact .inl h)
    by_cases sameK : k' = index
    · subst sameK
      cases Option.some.inj (by simpa [NatBindings.get] using found)
      by_cases isAl : entry = CompilerTyp.memberAlias entry.n
      · exact .inl ⟨isAl, λ eq => noUse (by rw [capturesUseSlot]; exact .inr (.inl ⟨isAl, eq.symm⟩))⟩
      · exact .inr (λ used => noUse (by rw [capturesUseSlot]; exact .inr (.inr ⟨isAl, used⟩)))
    · exact ih (by simpa [NatBindings.get, sameK] using found) noPrev

/-- Replace every exact `memberAlias key` capture with `memberAlias slot`. -/
private noncomputable def replaceExactAlias (key slot : Nat)
    (captures : NatBindings CompilerTyp) : NatBindings CompilerTyp :=
  match captures with
  | .empty => .empty
  | .set previous index entry =>
    (replaceExactAlias key slot previous).set index
      (@ite _ (entry = CompilerTyp.memberAlias key) (Classical.propDecidable _)
        (CompilerTyp.memberAlias slot) entry)

/-- Lookup in `replaceExactAlias` redirects exact `memberAlias key` entries and preserves all other slots. -/
private theorem replaceExactAliasGet (key slot : Nat) (captures : NatBindings CompilerTyp) (index : Nat) :
    replaceExactAlias key slot captures index =
      (captures index).map (λ entry =>
        @ite _ (entry = CompilerTyp.memberAlias key) (Classical.propDecidable _)
          (CompilerTyp.memberAlias slot) entry) := by
  induction captures with
  | empty => rfl
  | set previous key' entry ih =>
    by_cases same : key' = index
    · subst index
      simp [replaceExactAlias, NatBindings.get]
    · simpa [replaceExactAlias, NatBindings.get, same] using ih

/-- Replacing an alias that does not occur in a capture map leaves the map equal. -/
private theorem replaceExactAliasAbsent {key slot captures} (absent : ¬ capturesHaveAlias key captures) :
    replaceExactAlias key slot captures = captures := by
  induction captures with
  | empty => rfl
  | set previous index entry ih =>
    have neAlias : entry ≠ CompilerTyp.memberAlias key := λ h => absent (.inl h)
    have noPrev : ¬ capturesHaveAlias key previous := λ h => absent (.inr h)
    simp only [replaceExactAlias, ite_eq_right neAlias, ih noPrev]

/-- Relocating `memberAlias key` to `slot` is valid when `key` is unbound and only referenced through `memberAlias key`. -/
private def canPlaceAt (key slot : Nat) (argument : ExeVal) (runtime : ExeBindings)
    (compiled : CompilerTyp) : Prop :=
  key ≠ slot ∧
  runtime key = none ∧
  ¬ (key ≤ compiled.n ∧ compiled.captured key = none) ∧
  capturesHaveAlias key compiled.captured ∧
  ¬ capturesHaveNonAlias key compiled.captured ∧
  (runtime slot = some argument ∨ (runtime slot = none ∧ ¬ usesAmbientSlot slot compiled))

/-- Opening a function binder at an alias distinct from `key` and `slot` preserves `canPlaceAt`. -/
private theorem canPlaceAtOpen {key slot alias argument} (diffKey : alias ≠ key) (diffSlot : alias ≠ slot)
    (callee : FunctionType) :
    canPlaceAt key slot argument callee.runtime
      (CompilerTyp.instantiate ⟨callee.input.n + 1, callee.output.apply .only, callee.input.captured⟩
        (CompilerTyp.memberAlias alias)) ↔
    canPlaceAt key slot argument callee.runtime callee.input := by
  have hAliasNeKey : CompilerTyp.memberAlias alias ≠ CompilerTyp.memberAlias key :=
    λ eq => diffKey (congrArg Closure.n eq)
  have hNoSelf : (key ≤ callee.input.n + 1 ∧
      (callee.input.captured.set (callee.input.n + 1) (CompilerTyp.memberAlias alias)) key = none) ↔
      (key ≤ callee.input.n ∧ callee.input.captured key = none) := by
    by_cases atB : callee.input.n + 1 = key
    · have gt : ¬ key ≤ callee.input.n := by omega
      simp [NatBindings.get, atB, gt]
    · have sameLe : (key ≤ callee.input.n + 1) ↔ (key ≤ callee.input.n) := by omega
      simp [NatBindings.get, atB, sameLe]
  have hHaveAlias : capturesHaveAlias key
      (callee.input.captured.set (callee.input.n + 1) (CompilerTyp.memberAlias alias)) ↔
      capturesHaveAlias key callee.input.captured :=
    ⟨λ h => h.resolve_left hAliasNeKey, .inr⟩
  have hHaveNonAlias : capturesHaveNonAlias key
      (callee.input.captured.set (callee.input.n + 1) (CompilerTyp.memberAlias alias)) ↔
      capturesHaveNonAlias key callee.input.captured :=
    ⟨λ h => h.resolve_right (λ ⟨ne, _⟩ => ne rfl), .inl⟩
  have hUsesSlot := usesAmbientSlotOpen diffSlot callee
  simp only [canPlaceAt, CompilerTyp.instantiate] at hNoSelf hHaveAlias hHaveNonAlias hUsesSlot ⊢
  rw [hNoSelf, hHaveAlias, hHaveNonAlias, hUsesSlot]

/-- Substituting a hypothetical slot `key` into a closure, relocating `memberAlias key` to `slot` when safe. -/
private noncomputable def substClosureToSlot (key slot : Nat) (argument : ExeVal)
    (runtime : ExeBindings) (compiled : CompilerTyp) : SemTyp :=
  @ite _ (canPlaceAt key slot argument runtime compiled) (Classical.propDecidable _)
    (.closure (runtime.set slot argument)
      ⟨compiled.n, compiled.value, replaceExactAlias key slot compiled.captured⟩)
    (@ite _ (runtime key = none ∧ usesAmbientSlot key compiled) (Classical.propDecidable _)
      (.closure (runtime.set key argument) compiled)
      (.closure runtime compiled))

/-- Substituting a hypothetical slot `key` throughout a semantic type while keeping unused closures untouched. -/
private noncomputable def substSemToSlot (key slot : Nat) (argument : ExeVal) (ty : SemTyp) : SemTyp :=
  match ty with
  | .closure runtime compiled => substClosureToSlot key slot argument runtime compiled
  | .meet left right => .meet (substSemToSlot key slot argument left) (substSemToSlot key slot argument right)
  | .join left right => .join (substSemToSlot key slot argument left) (substSemToSlot key slot argument right)

/-- Upper bound on all lexical and runtime indices occurring anywhere in a semantic type. -/
private def semMaxIndex (ty : SemTyp) : Nat :=
  match ty with
  | .closure runtime compiled =>
    max (CompilerTyp.scopeIndex compiled) ((bindingKeys runtime).foldl max 0)
  | .meet left right
  | .join left right => max (semMaxIndex left) (semMaxIndex right)

/-- Every key in a list lies at or below `foldl max init`. -/
private theorem memLeFoldlMax {list : List Nat} {init : Nat} {x} (mem : x ∈ list) :
    x ≤ list.foldl max init := by
  induction list generalizing init with
  | nil => cases mem
  | cons head tail ih =>
    have initLe : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a := by
      intro l
      induction l with
      | nil => intro a; exact Nat.le_refl a
      | cons h t iht => intro a; exact Nat.le_trans (Nat.le_max_left a h) (iht _)
    rcases List.mem_cons.mp mem with rfl | tailMem
    · exact Nat.le_trans (Nat.le_max_right init x) (initLe tail (max init x))
    · exact ih tailMem

/-- Any key strictly above `semMaxIndex` is untouched by `substSemToSlot`. -/
private theorem substSemToSlotFresh {key slot argument ty} (fresh : semMaxIndex ty < key) :
    substSemToSlot key slot argument ty = ty := by
  induction ty with
  | closure runtime compiled =>
    simp only [semMaxIndex] at fresh
    have unused : ¬ usesAmbientSlot key compiled := notUsesAmbientSlotOfLt (Nat.max_lt.mp fresh).1
    have noPlace : ¬ canPlaceAt key slot argument runtime compiled :=
      λ place => unused (.inr (capturesUseSlotSplit.mpr (.inl place.2.2.2.1)))
    have noFill : ¬ (runtime key = none ∧ usesAmbientSlot key compiled) := λ h => unused h.2
    simp only [substSemToSlot, substClosureToSlot, ite_eq_right noPlace, ite_eq_right noFill]
  | meet left right leftIH rightIH =>
    simp only [semMaxIndex] at fresh
    obtain ⟨lLt, rLt⟩ := Nat.max_lt.mp fresh
    simp only [substSemToSlot, leftIH lLt, rightIH rLt]
  | join left right leftIH rightIH =>
    simp only [semMaxIndex] at fresh
    obtain ⟨lLt, rLt⟩ := Nat.max_lt.mp fresh
    simp only [substSemToSlot, leftIH lLt, rightIH rLt]

/-- Substituting a key in an opened function output lands either at `slot` (when safe) or at `key`. -/
private theorem substOpenOutputCases {key slot argument} {fn : FunctionType}
    (freshKey : CompilerTyp.scopeIndex fn.input + 1 < key) (keyNeSlot : key ≠ slot)
    (rtFresh : fn.runtime key = none) :
    (substSemToSlot key slot argument (fn.openOutput key) =
        fn.openOutput slot (fn.runtime.set slot argument) ∧
      (fn.runtime slot = some argument ∨ (fn.runtime slot = none ∧ ¬ usesAmbientSlot slot fn.input))) ∨
    (substSemToSlot key slot argument (fn.openOutput key) =
        fn.openOutput key (fn.runtime.set key argument) ∧
      ¬ (fn.runtime slot = some argument ∨ (fn.runtime slot = none ∧ ¬ usesAmbientSlot slot fn.input))) := by
  let opened := CompilerTyp.instantiate ⟨fn.input.n + 1, fn.output.apply .only, fn.input.captured⟩
    (CompilerTyp.memberAlias key)
  have scopeDecomp : fn.input.n ≤ CompilerTyp.scopeIndex fn.input ∧
      CompilerTyp.bindingIndex fn.input.captured ≤ CompilerTyp.scopeIndex fn.input := by
    cases fn.input with
    | mk _ _ _ =>
      rw [CompilerTyp.scopeIndex]
      exact ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩
  have noOwnKey : ¬ (key ≤ opened.n ∧ opened.captured key = none) := by
    intro h
    dsimp only [opened, CompilerTyp.instantiate] at h
    omega
  have hasAlias : capturesHaveAlias key opened.captured := .inl rfl
  have noCapKey : ¬ capturesUseSlot key fn.input.captured :=
    λ used => Nat.not_le.mpr (Nat.lt_of_le_of_lt (Nat.le_trans scopeDecomp.2 (Nat.le_succ _)) freshKey)
      (capturesUseSlotBound used)
  have noNonAlias : ¬ capturesHaveNonAlias key opened.captured := by
    rintro (hPrev | ⟨hNe, _⟩)
    · exact noCapKey (capturesUseSlotSplit.mpr (.inr hPrev))
    · exact hNe rfl
  have absentInInput : ¬ capturesHaveAlias key fn.input.captured :=
    λ h => noCapKey (capturesUseSlotSplit.mpr (.inl h))
  have usesKeyOpen : usesAmbientSlot key opened :=
    .inr (capturesUseSlotSplit.mpr (.inl hasAlias))
  have slotEquiv : usesAmbientSlot slot opened ↔ usesAmbientSlot slot fn.input :=
    usesAmbientSlotOpen keyNeSlot fn
  by_cases slotOk : fn.runtime slot = some argument ∨ (fn.runtime slot = none ∧ ¬ usesAmbientSlot slot fn.input)
  · left
    have place : canPlaceAt key slot argument fn.runtime opened :=
      ⟨keyNeSlot, rtFresh, noOwnKey, hasAlias, noNonAlias, by simpa only [slotEquiv] using slotOk⟩
    refine ⟨?_, slotOk⟩
    dsimp only [FunctionType.openOutput, substSemToSlot, substClosureToSlot]
    change (@ite _ (canPlaceAt key slot argument fn.runtime opened) (Classical.propDecidable _) _ _) = _
    rw [ite_eq_left place]
    simp only [CompilerTyp.instantiate, replaceExactAlias, ↓reduceIte, replaceExactAliasAbsent absentInInput]
  · right
    have noPlace : ¬ canPlaceAt key slot argument fn.runtime opened :=
      λ place => slotOk (by simpa only [slotEquiv] using place.2.2.2.2.2)
    refine ⟨?_, slotOk⟩
    dsimp only [FunctionType.openOutput, substSemToSlot, substClosureToSlot]
    change (@ite _ (canPlaceAt key slot argument fn.runtime opened) (Classical.propDecidable _) _ _) = _
    rw [ite_eq_right noPlace, ite_eq_left ⟨rtFresh, usesKeyOpen⟩]

/-- Relocating an exact-capture closure between `rt.set key arg` and `rt.set slot arg` preserves subtyping. -/
private theorem subExactRelocate {context key slot argument runtime compiled}
    (exact : exactCaptures compiled) (place : canPlaceAt key slot argument runtime compiled) (up : Bool) :
    directed up context (.closure (runtime.set key argument) compiled)
      (.closure (runtime.set slot argument) ⟨compiled.n, compiled.value, replaceExactAlias key slot compiled.captured⟩) := by
  obtain ⟨_, _, noOwnKey, _, noNonAlias, slotOk⟩ := place
  rcases compiled with ⟨level, value, captures⟩
  dsimp only at exact noOwnKey noNonAlias slotOk
  have hCapAgree : ∀ {caps : NatBindings CompilerTyp} (_ex : ExactCapturesBindings caps)
      (_noNon : ¬ capturesHaveNonAlias key caps)
      (_slotCap : runtime slot = some argument ∨ (runtime slot = none ∧ ¬ capturesUseSlot slot caps))
      (index : Nat) (_unshadowed : caps index = none → index ≠ key ∧ (runtime slot = some argument ∨ index ≠ slot)),
      slotAgreement (runtime.set key argument) (runtime.set slot argument) caps
        (replaceExactAlias key slot caps) index := by
    intro caps ex
    induction ex with
    | empty =>
      intro _ _ index unsh
      obtain ⟨neKey, slotSide⟩ := unsh rfl
      refine .runtime (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩) (sameBindingAt ?_)
      simp only [NatBindings.get, ite_eq_right (Ne.symm neKey)]
      rcases slotSide with hasSlot | neSlot
      · by_cases eqSlot : slot = index
        · subst index; simp [hasSlot]
        · simp [eqSlot]
      · simp [Ne.symm neSlot]
    | @set prev eKey depth inner body _ innerEx prevIH innerIH =>
      intro noNon slotCap index unsh
      have noNonPrev : ¬ capturesHaveNonAlias key prev := λ h => noNon (.inl h)
      by_cases same : eKey = index
      · subst index
        by_cases isKeyAlias : (⟨depth, .TOnlyMember body body, inner⟩ : CompilerTyp) = CompilerTyp.memberAlias key
        · refine .runtime (leftSlot := key) (rightSlot := slot)
            (.inr (by simp [NatBindings.get, isKeyAlias]))
            (.inr (by rw [replaceExactAliasGet, NatBindings.get, ite_eq_left rfl]; simp only [Option.map, ite_eq_left isKeyAlias]))
            (λ _ => .runtime (value := argument) (by simp [NatBindings.get]) (by simp [NatBindings.get]))
        · by_cases isOtherAlias : (⟨depth, .TOnlyMember body body, inner⟩ : CompilerTyp) = CompilerTyp.memberAlias depth
          · have depthNeKey : depth ≠ key := λ eq => isKeyAlias (eq ▸ isOtherAlias)
            refine .runtime (leftSlot := depth) (rightSlot := depth)
              (.inr (by simp [NatBindings.get, isOtherAlias]))
              (.inr (by rw [replaceExactAliasGet, NatBindings.get, ite_eq_left rfl]; simp only [Option.map, ite_eq_right isKeyAlias, isOtherAlias]))
              (sameBindingAt ?_)
            simp only [NatBindings.get, ite_eq_right (Ne.symm depthNeKey)]
            rcases slotCap with hasSlot | ⟨_, noSlotCaps⟩
            · by_cases eqSlot : slot = depth
              · subst depth; simp [hasSlot]
              · simp [eqSlot]
            · have depthNeSlot : depth ≠ slot :=
                λ eq => noSlotCaps (by rw [capturesUseSlot]; exact .inr (.inl ⟨isOtherAlias, eq.symm⟩))
              simp [Ne.symm depthNeSlot]
          · have noInnerSelf : ¬ (key ≤ depth ∧ inner key = none) :=
              λ h => noNon (.inr ⟨isOtherAlias, .inl h⟩)
            have noInnerCaps : ¬ capturesUseSlot key inner :=
              λ h => noNon (.inr ⟨isOtherAlias, .inr h⟩)
            have innerSlotCap : runtime slot = some argument ∨ (runtime slot = none ∧ ¬ capturesUseSlot slot inner) := by
              rcases slotCap with hasSlot | ⟨rtSlotNone, noSlotCaps⟩
              · exact .inl hasSlot
              · exact .inr ⟨rtSlotNone, λ h => noSlotCaps (by rw [capturesUseSlot]; exact .inr (.inr ⟨isOtherAlias, .inr h⟩))⟩
            have innerNoNon : ¬ capturesHaveNonAlias key inner :=
              λ h => noInnerCaps (capturesUseSlotSplit.mpr (.inr h))
            have innerAbsent : ¬ capturesHaveAlias key inner :=
              λ h => noInnerCaps (capturesUseSlotSplit.mpr (.inl h))
            refine .member (leftN := depth) (rightN := depth) (leftBody := body) (rightBody := body)
              (by simp [NatBindings.get])
              (by rw [replaceExactAliasGet, NatBindings.get, ite_eq_left rfl]; simp only [Option.map, ite_eq_right isKeyAlias])
              innerEx innerEx (λ ctx' dir => ?_)
            have hSub := subClosureByAgreement (context := ctx') body (λ i iLe => innerIH innerNoNon innerSlotCap i (λ unshI => by
              refine ⟨λ eq => by subst eq; exact noInnerSelf ⟨iLe, unshI⟩, ?_⟩
              rcases slotCap with hasSlot | ⟨_, noSlotCaps⟩
              · exact .inl hasSlot
              · exact .inr (λ eq => by
                  subst eq
                  exact noSlotCaps (by rw [capturesUseSlot]; exact .inr (.inr ⟨isOtherAlias, .inl ⟨iLe, unshI⟩⟩))))) dir
            simpa only [replaceExactAliasAbsent innerAbsent] using hSub
      · have prevSlotCap : runtime slot = some argument ∨ (runtime slot = none ∧ ¬ capturesUseSlot slot prev) := by
          rcases slotCap with hasSlot | ⟨rtSlotNone, noSlotCaps⟩
          · exact .inl hasSlot
          · exact .inr ⟨rtSlotNone, λ h => noSlotCaps (by rw [capturesUseSlot]; exact .inl h)⟩
        exact slotAgreementSetNe same (prevIH noNonPrev prevSlotCap index
          (λ unshPrev => unsh (by simpa [NatBindings.get, same] using unshPrev)))
  have topSlotCap : runtime slot = some argument ∨ (runtime slot = none ∧ ¬ capturesUseSlot slot captures) := by
    rcases slotOk with hasSlot | ⟨rtSlotNone, noUsesSlot⟩
    · exact .inl hasSlot
    · exact .inr ⟨rtSlotNone, λ h => noUsesSlot (.inr h)⟩
  refine subClosureByAgreement value (λ index inScope =>
    hCapAgree exact noNonAlias topSlotCap index (λ unsh => ?_)) up
  refine ⟨λ eq => by subst eq; exact noOwnKey ⟨inScope, unsh⟩, ?_⟩
  rcases slotOk with hasSlot | ⟨_, noUsesSlot⟩
  · exact .inl hasSlot
  · exact .inr (λ eq => by subst eq; exact noUsesSlot (.inl ⟨inScope, unsh⟩))

/-- Substituting a hypothetical slot `key` preserves `Sub`, `SameBinding`, and `Has`,
relocating exact `memberAlias key` captures to `slot` whenever safe and keeping unused closures unchanged. -/
private theorem substSubToSlot {key slot argument argBase}
    (argTyped : HasType argument.captured .empty argument.value.asTrm argBase)
    (argClosed : semScoped .empty argBase)
    {context targetCtx left right}
    (sub : Sub context left right)
    (ctxMatch : ∀ (index : Nat),
      if index = key then
        targetCtx key = none ∧
        ∀ (entry : SemTyp) (_found : context key = some entry),
          Sub targetCtx argBase (substSemToSlot key slot argument entry)
      else
        match context index with
        | none => targetCtx index = none
        | some entry => targetCtx index = some (substSemToSlot key slot argument entry)) :
    Sub targetCtx (substSemToSlot key slot argument left) (substSemToSlot key slot argument right) := by
  have closedCompat : ∀ {ty : SemTyp} (_cl : semScoped .empty ty) (ctx : NatBindings SemTyp) (dir : Bool),
      directed dir ctx ty (substSemToSlot key slot argument ty) := by
    intro ty
    induction ty with
    | closure rt compiled =>
      intro cl ctx dir
      simp only [substSemToSlot, substClosureToSlot]
      by_cases hPl : canPlaceAt key slot argument rt compiled
      · rw [ite_eq_left hPl]
        have hRel := subExactRelocate (context := ctx) (capScopedExact cl.1) hPl dir
        have hFill := subClosedRt (context := ctx) (rightRuntime := rt.set key argument) cl (λ idx v f => by
          by_cases eqK : key = idx
          · subst eqK; rw [hPl.2.1] at f; cases f
          · rw [NatBindings.get, ite_eq_right eqK]; exact f) dir
        cases dir
        · exact .sub_trans hRel hFill
        · exact .sub_trans hFill hRel
      · rw [ite_eq_right hPl]
        by_cases hFl : rt key = none ∧ usesAmbientSlot key compiled
        · rw [ite_eq_left hFl]
          exact subClosedRt cl (λ idx v f => by
            by_cases eqK : key = idx
            · subst eqK; rw [hFl.1] at f; cases f
            · rw [NatBindings.get, ite_eq_right eqK]; exact f) dir
        · rw [ite_eq_right hFl]
          exact subClosedRt cl (λ _ _ f => f) dir
    | meet l r lIH rIH =>
      intro cl ctx dir
      cases dir
      · exact .sub_and2 (.sub_and11 (lIH cl.1 ctx false)) (.sub_and12 (rIH cl.2 ctx false))
      · exact .sub_and2 (.sub_and11 (lIH cl.1 ctx true)) (.sub_and12 (rIH cl.2 ctx true))
    | join l r lIH rIH =>
      intro cl ctx dir
      cases dir
      · exact .sub_or1 (.sub_or21 (lIH cl.1 ctx false)) (.sub_or22 (rIH cl.2 ctx false))
      · exact .sub_or1 (.sub_or21 (lIH cl.1 ctx true)) (.sub_or22 (rIH cl.2 ctx true))
  have stepMatch : ∀ {c₁ c₂ : NatBindings SemTyp}
      (_m : ∀ (index : Nat),
        if index = key then
          c₂ key = none ∧
          ∀ (entry : SemTyp) (_found : c₁ key = some entry),
            Sub c₂ argBase (substSemToSlot key slot argument entry)
        else
          match c₁ index with
          | none => c₂ index = none
          | some entry => c₂ index = some (substSemToSlot key slot argument entry))
      (fresh : Nat) (input : SemTyp) (_neKey : fresh ≠ key) (_absent : c₂ fresh = none),
      ∀ (index : Nat),
        if index = key then
          (c₂.set fresh (substSemToSlot key slot argument input)) key = none ∧
          ∀ (entry : SemTyp) (_found : (c₁.set fresh input) key = some entry),
            Sub (c₂.set fresh (substSemToSlot key slot argument input)) argBase
              (substSemToSlot key slot argument entry)
        else
          match (c₁.set fresh input) index with
          | none => (c₂.set fresh (substSemToSlot key slot argument input)) index = none
          | some entry =>
            (c₂.set fresh (substSemToSlot key slot argument input)) index =
              some (substSemToSlot key slot argument entry) := by
    intro c₁ c₂ m fresh input neKey absent index
    by_cases eqKey : index = key
    · subst index
      simp only [↓reduceIte, NatBindings.get, ite_eq_right neKey]
      have mk := m key
      simp only [↓reduceIte] at mk
      refine ⟨mk.1, λ entry found => subWeaken (mk.2 entry found) (λ i e f => natBindingsSetWeaken absent f)⟩
    · simp only [eqKey, ↓reduceIte]
      by_cases eqFresh : fresh = index
      · subst index
        simp [NatBindings.get]
      · simp only [NatBindings.get, ite_eq_right eqFresh]
        have mi := m index
        simp only [eqKey, ↓reduceIte] at mi
        exact mi
  have substRtLookup : ∀ (rt : ExeBindings) (c : CompilerTyp) (idx : Nat)
      (_inScope : idx ≤ c.n) (_unsh : c.captured idx = none),
      (@ite _ (canPlaceAt key slot argument rt c) (Classical.propDecidable _) (rt.set slot argument)
        (@ite _ (rt key = none ∧ usesAmbientSlot key c) (Classical.propDecidable _) (rt.set key argument)
          rt)) idx = fillRuntime key argument rt idx := by
    intro rt c idx inScope unsh
    rw [fillRuntimeGet]
    by_cases eqKey : idx = key
    · subst idx
      have noPlace : ¬ canPlaceAt key slot argument rt c := λ p => p.2.2.1 ⟨inScope, unsh⟩
      rw [ite_eq_right noPlace]
      cases hRt : rt key with
      | none =>
        have hCond : (none : Option ExeVal) = none ∧ usesAmbientSlot key c := ⟨rfl, .inl ⟨inScope, unsh⟩⟩
        rw [ite_eq_left hCond]
        simp [NatBindings.get]
      | some v =>
        have hNoCond : ¬ ((some v : Option ExeVal) = none ∧ usesAmbientSlot key c) := λ h => by cases h.1
        rw [ite_eq_right hNoCond]
        simp [hRt]
    · simp only [eqKey, ↓reduceIte]
      by_cases hPl : canPlaceAt key slot argument rt c
      · rw [ite_eq_left hPl]
        by_cases eqSlot : slot = idx
        · subst idx
          rcases hPl.2.2.2.2.2 with hasSlot | ⟨_, noSlot⟩
          · simp [NatBindings.get, hasSlot]
          · exact False.elim (noSlot (.inl ⟨inScope, unsh⟩))
        · simp [NatBindings.get, eqSlot]
      · rw [ite_eq_right hPl]
        by_cases hFl : rt key = none ∧ usesAmbientSlot key c
        · rw [ite_eq_left hFl]; simp [NatBindings.get, Ne.symm eqKey]
        · rw [ite_eq_right hFl]
  let substFn (fn : FunctionType) : FunctionType :=
    @ite _ (canPlaceAt key slot argument fn.runtime fn.input) (Classical.propDecidable _)
      ⟨fn.runtime.set slot argument,
        ⟨fn.input.n, fn.input.value, replaceExactAlias key slot fn.input.captured⟩, fn.output⟩
      (@ite _ (fn.runtime key = none ∧ usesAmbientSlot key fn.input) (Classical.propDecidable _)
        ⟨fn.runtime.set key argument, fn.input, fn.output⟩
        fn)
  have substFnAsType : ∀ (fn : FunctionType), substSemToSlot key slot argument fn.asType = (substFn fn).asType := by
    intro fn
    dsimp only [FunctionType.asType, substSemToSlot, substClosureToSlot, substFn]
    by_cases hPl : canPlaceAt key slot argument fn.runtime fn.input
    · have hPl' : canPlaceAt key slot argument fn.runtime { fn.input with value := .TFn fn.input.value fn.output } := hPl
      rw [ite_eq_left hPl', ite_eq_left hPl]
    · have hPl' : ¬ canPlaceAt key slot argument fn.runtime { fn.input with value := .TFn fn.input.value fn.output } := hPl
      rw [ite_eq_right hPl', ite_eq_right hPl]
      by_cases hFl : fn.runtime key = none ∧ usesAmbientSlot key fn.input
      · have hFl' : fn.runtime key = none ∧ usesAmbientSlot key { fn.input with value := .TFn fn.input.value fn.output } := hFl
        rw [ite_eq_left hFl', ite_eq_left hFl]
      · have hFl' : ¬ (fn.runtime key = none ∧ usesAmbientSlot key { fn.input with value := .TFn fn.input.value fn.output }) := hFl
        rw [ite_eq_right hFl', ite_eq_right hFl]
  have substFnInput : ∀ (fn : FunctionType), substSemToSlot key slot argument fn.inputType = (substFn fn).inputType := by
    intro fn
    dsimp only [FunctionType.inputType, substSemToSlot, substClosureToSlot, substFn]
    by_cases hPl : canPlaceAt key slot argument fn.runtime fn.input
    · simp only [ite_eq_left hPl]
    · simp only [ite_eq_right hPl]
      by_cases hFl : fn.runtime key = none ∧ usesAmbientSlot key fn.input
      · simp only [ite_eq_left hFl]
      · simp only [ite_eq_right hFl]
  have substFnOpen : ∀ (fn : FunctionType) (fresh : Nat) (_neKey : fresh ≠ key) (_neSlot : fresh ≠ slot),
      substSemToSlot key slot argument (fn.openOutput fresh) = (substFn fn).openOutput fresh := by
    intro fn fresh neKey neSlot
    have hPlace := canPlaceAtOpen (argument := argument) neKey neSlot fn
    have hUses := usesAmbientSlotOpen neKey fn
    have hAliasNeKey : CompilerTyp.memberAlias fresh ≠ CompilerTyp.memberAlias key :=
      λ eq => neKey (congrArg Closure.n eq)
    dsimp only [FunctionType.openOutput, substSemToSlot, substClosureToSlot, substFn]
    by_cases hp : canPlaceAt key slot argument fn.runtime fn.input
    · rw [ite_eq_left (hPlace.mpr hp), ite_eq_left hp]
      simp only [CompilerTyp.instantiate, replaceExactAlias, ite_eq_right hAliasNeKey]
    · rw [ite_eq_right (λ h => hp (hPlace.mp h)), ite_eq_right hp]
      by_cases hu : fn.runtime key = none ∧ usesAmbientSlot key fn.input
      · rw [ite_eq_left ⟨hu.1, hUses.mpr hu.2⟩, ite_eq_left hu]
      · rw [ite_eq_right (λ h => hu ⟨h.1, hUses.mp h.2⟩), ite_eq_right hu]
  let substPure (pure : PureClosure) : PureClosure :=
    let c : CompilerTyp := ⟨pure.n, .TTop, pure.captured⟩
    { pure with
      runtime := @ite _ (canPlaceAt key slot argument pure.runtime c) (Classical.propDecidable _)
        (pure.runtime.set slot argument)
        (@ite _ (pure.runtime key = none ∧ usesAmbientSlot key c) (Classical.propDecidable _)
          (pure.runtime.set key argument) pure.runtime)
      captured := @ite _ (canPlaceAt key slot argument pure.runtime c) (Classical.propDecidable _)
        (replaceExactAlias key slot pure.captured) pure.captured }
  have substSelection : ∀ (pure : PureClosure),
      substSemToSlot key slot argument (selection pure) = selection (substPure pure) := by
    intro pure
    dsimp only [selection, substSemToSlot, substClosureToSlot, substPure]
    by_cases hPl : canPlaceAt key slot argument pure.runtime ⟨pure.n, .TTop, pure.captured⟩
    · have hPl' : canPlaceAt key slot argument pure.runtime ⟨pure.n, .TOnlySelection pure.value, pure.captured⟩ := hPl
      simp only [ite_eq_left hPl', ite_eq_left hPl]
    · have hPl' : ¬ canPlaceAt key slot argument pure.runtime ⟨pure.n, .TOnlySelection pure.value, pure.captured⟩ := hPl
      simp only [ite_eq_right hPl', ite_eq_right hPl]
      by_cases hFl : pure.runtime key = none ∧ usesAmbientSlot key ⟨pure.n, .TTop, pure.captured⟩
      · have hFl' : pure.runtime key = none ∧ usesAmbientSlot key ⟨pure.n, .TOnlySelection pure.value, pure.captured⟩ := hFl
        simp only [ite_eq_left hFl', ite_eq_left hFl]
      · have hFl' : ¬ (pure.runtime key = none ∧ usesAmbientSlot key ⟨pure.n, .TOnlySelection pure.value, pure.captured⟩) := hFl
        simp only [ite_eq_right hFl', ite_eq_right hFl]
  let substMember (mem : MemberType) : MemberType :=
    @ite _ (canPlaceAt key slot argument mem.runtime mem.lower) (Classical.propDecidable _)
      ⟨mem.runtime.set slot argument,
        ⟨mem.lower.n, mem.lower.value, replaceExactAlias key slot mem.lower.captured⟩, mem.upper⟩
      (@ite _ (mem.runtime key = none ∧ usesAmbientSlot key mem.lower) (Classical.propDecidable _)
        ⟨mem.runtime.set key argument, mem.lower, mem.upper⟩
        mem)
  have substMemberAs : ∀ (mem : MemberType),
      substSemToSlot key slot argument mem.asType = (substMember mem).asType := by
    intro mem
    dsimp only [MemberType.asType, substSemToSlot, substClosureToSlot, substMember]
    by_cases hPl : canPlaceAt key slot argument mem.runtime mem.lower
    · have hPl' : canPlaceAt key slot argument mem.runtime { mem.lower with value := .TOnlyMember mem.lower.value mem.upper } := hPl
      rw [ite_eq_left hPl', ite_eq_left hPl]
    · have hPl' : ¬ canPlaceAt key slot argument mem.runtime { mem.lower with value := .TOnlyMember mem.lower.value mem.upper } := hPl
      rw [ite_eq_right hPl', ite_eq_right hPl]
      by_cases hFl : mem.runtime key = none ∧ usesAmbientSlot key mem.lower
      · have hFl' : mem.runtime key = none ∧ usesAmbientSlot key { mem.lower with value := .TOnlyMember mem.lower.value mem.upper } := hFl
        rw [ite_eq_left hFl', ite_eq_left hFl]
      · have hFl' : ¬ (mem.runtime key = none ∧ usesAmbientSlot key { mem.lower with value := .TOnlyMember mem.lower.value mem.upper }) := hFl
        rw [ite_eq_right hFl', ite_eq_right hFl]
  have substMemberLo : ∀ (mem : MemberType),
      substSemToSlot key slot argument mem.lowerType = (substMember mem).lowerType := by
    intro mem
    dsimp only [MemberType.lowerType, substSemToSlot, substClosureToSlot, substMember]
    by_cases hPl : canPlaceAt key slot argument mem.runtime mem.lower
    · simp only [ite_eq_left hPl]
    · simp only [ite_eq_right hPl]
      by_cases hFl : mem.runtime key = none ∧ usesAmbientSlot key mem.lower
      · simp only [ite_eq_left hFl]
      · simp only [ite_eq_right hFl]
  have substMemberHi : ∀ (mem : MemberType),
      substSemToSlot key slot argument mem.upperType = (substMember mem).upperType := by
    intro mem
    dsimp only [MemberType.upperType, substSemToSlot, substClosureToSlot, substMember]
    by_cases hPl : canPlaceAt key slot argument mem.runtime mem.lower
    · have hPl' : canPlaceAt key slot argument mem.runtime { mem.lower with value := mem.upper } := hPl
      rw [ite_eq_left hPl', ite_eq_left hPl]
    · have hPl' : ¬ canPlaceAt key slot argument mem.runtime { mem.lower with value := mem.upper } := hPl
      rw [ite_eq_right hPl', ite_eq_right hPl]
      by_cases hFl : mem.runtime key = none ∧ usesAmbientSlot key mem.lower
      · have hFl' : mem.runtime key = none ∧ usesAmbientSlot key { mem.lower with value := mem.upper } := hFl
        rw [ite_eq_left hFl', ite_eq_left hFl]
      · have hFl' : ¬ (mem.runtime key = none ∧ usesAmbientSlot key { mem.lower with value := mem.upper }) := hFl
        rw [ite_eq_right hFl', ite_eq_right hFl]
  have substPureUnshadowed : ∀ (rt : ExeBindings) {n : Nat} (p : Pure n) (cap : NatBindings CompilerTyp) (idx : Nat)
      (_inScope : idx ≤ n) (_unsh : cap idx = none),
      (substPure ⟨rt, n, p, cap⟩).captured idx = none ∧
      (substPure ⟨rt, n, p, cap⟩).runtime idx = fillRuntime key argument rt idx := by
    intro rt n p cap idx inScope unsh
    have hRt := substRtLookup rt ⟨n, .TTop, cap⟩ idx inScope unsh
    dsimp only [substPure]
    by_cases hPl : canPlaceAt key slot argument rt ⟨n, .TTop, cap⟩
    · simp only [ite_eq_left hPl]
      rw [ite_eq_left hPl] at hRt
      exact ⟨by rw [replaceExactAliasGet, unsh]; rfl, hRt⟩
    · simp only [ite_eq_right hPl]
      rw [ite_eq_right hPl] at hRt
      by_cases hFl : rt key = none ∧ usesAmbientSlot key ⟨n, .TTop, cap⟩
      · simp only [ite_eq_left hFl]
        rw [ite_eq_left hFl] at hRt
        exact ⟨unsh, hRt⟩
      · simp only [ite_eq_right hFl]
        rw [ite_eq_right hFl] at hRt
        exact ⟨unsh, hRt⟩
  refine Sub.rec
    (motive_1 := λ c l r _ => ∀ {c₂}
      (_m : ∀ (index : Nat),
        if index = key then
          c₂ key = none ∧
          ∀ (entry : SemTyp) (_found : c key = some entry),
            Sub c₂ argBase (substSemToSlot key slot argument entry)
        else
          match c index with
          | none => c₂ index = none
          | some entry => c₂ index = some (substSemToSlot key slot argument entry)),
      Sub c₂ (substSemToSlot key slot argument l) (substSemToSlot key slot argument r))
    (motive_2 := λ c li ri l r _ => ∀ {c₂}
      (_m : ∀ (index : Nat),
        if index = key then
          c₂ key = none ∧
          ∀ (entry : SemTyp) (_found : c key = some entry),
            Sub c₂ argBase (substSemToSlot key slot argument entry)
        else
          match c index with
          | none => c₂ index = none
          | some entry => c₂ index = some (substSemToSlot key slot argument entry)),
      SameBinding c₂ li ri (fillRuntime key argument l) (fillRuntime key argument r))
    (motive_3 := λ c p t _ => ∀ {c₂}
      (_m : ∀ (index : Nat),
        if index = key then
          c₂ key = none ∧
          ∀ (entry : SemTyp) (_found : c key = some entry),
            Sub c₂ argBase (substSemToSlot key slot argument entry)
        else
          match c index with
          | none => c₂ index = none
          | some entry => c₂ index = some (substSemToSlot key slot argument entry)),
      Has c₂ (substPure p) (substSemToSlot key slot argument t))
    (motive_4 := λ _ _ _ _ _ _ _ _ => True)
    (motive_5 := λ _ _ _ _ _ _ => True)
    (t := sub) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ctxMatch
  · intro _ rt n cap r c₂ _
    dsimp only [substSemToSlot, substClosureToSlot]
    by_cases hPl : canPlaceAt key slot argument rt ⟨n, .TBot, cap⟩
    · rw [ite_eq_left hPl]; exact .sub_bot _
    · rw [ite_eq_right hPl]
      by_cases hFl : rt key = none ∧ usesAmbientSlot key ⟨n, .TBot, cap⟩
      · rw [ite_eq_left hFl]; exact .sub_bot _
      · rw [ite_eq_right hFl]; exact .sub_bot _
  · intro _ rt n cap l c₂ _
    dsimp only [substSemToSlot, substClosureToSlot]
    by_cases hPl : canPlaceAt key slot argument rt ⟨n, .TTop, cap⟩
    · rw [ite_eq_left hPl]; exact .sub_top _
    · rw [ite_eq_right hPl]
      by_cases hFl : rt key = none ∧ usesAmbientSlot key ⟨n, .TTop, cap⟩
      · rw [ite_eq_left hFl]; exact .sub_top _
      · rw [ite_eq_right hFl]; exact .sub_top _
  · intro _ rt₁ rt₂ n₁ n₂ cap₁ cap₂ c₂ _
    dsimp only [substSemToSlot, substClosureToSlot]
    by_cases h1 : canPlaceAt key slot argument rt₁ ⟨n₁, .TLit, cap₁⟩ <;>
    · (try rw [ite_eq_left h1]); (try rw [ite_eq_right h1])
      by_cases h2 : rt₁ key = none ∧ usesAmbientSlot key ⟨n₁, .TLit, cap₁⟩ <;>
      · (try rw [ite_eq_left h2]); (try rw [ite_eq_right h2])
        by_cases h3 : canPlaceAt key slot argument rt₂ ⟨n₂, .TLit, cap₂⟩ <;>
        · (try rw [ite_eq_left h3]); (try rw [ite_eq_right h3])
          by_cases h4 : rt₂ key = none ∧ usesAmbientSlot key ⟨n₂, .TLit, cap₂⟩ <;>
          · (try rw [ite_eq_left h4]); (try rw [ite_eq_right h4])
            exact .sub_lit
  · intro _ _ _ _ _ ih c₂ m; exact .sub_and11 (ih m)
  · intro _ _ _ _ _ ih c₂ m; exact .sub_and12 (ih m)
  · intro _ _ _ _ _ _ ih₁ ih₂ c₂ m; exact .sub_and2 (ih₁ m) (ih₂ m)
  · intro _ _ _ _ _ ih c₂ m; exact .sub_or21 (ih m)
  · intro _ _ _ _ _ ih c₂ m; exact .sub_or22 (ih m)
  · intro _ _ _ _ _ _ ih₁ ih₂ c₂ m; exact .sub_or1 (ih₁ m) (ih₂ m)
  · intro _ rt n first second cap c₂ _
    dsimp only [substSemToSlot, substClosureToSlot]
    by_cases hPl : canPlaceAt key slot argument rt ⟨n, .TAnd first second, cap⟩
    · have hPl1 : canPlaceAt key slot argument rt ⟨n, first, cap⟩ := hPl
      have hPl2 : canPlaceAt key slot argument rt ⟨n, second, cap⟩ := hPl
      rw [ite_eq_left hPl, ite_eq_left hPl1, ite_eq_left hPl2]; exact .sub_and_open
    · have hPl1 : ¬ canPlaceAt key slot argument rt ⟨n, first, cap⟩ := hPl
      have hPl2 : ¬ canPlaceAt key slot argument rt ⟨n, second, cap⟩ := hPl
      rw [ite_eq_right hPl, ite_eq_right hPl1, ite_eq_right hPl2]
      by_cases hFl : rt key = none ∧ usesAmbientSlot key ⟨n, .TAnd first second, cap⟩
      · have hFl1 : rt key = none ∧ usesAmbientSlot key ⟨n, first, cap⟩ := hFl
        have hFl2 : rt key = none ∧ usesAmbientSlot key ⟨n, second, cap⟩ := hFl
        rw [ite_eq_left hFl, ite_eq_left hFl1, ite_eq_left hFl2]; exact .sub_and_open
      · have hFl1 : ¬ (rt key = none ∧ usesAmbientSlot key ⟨n, first, cap⟩) := hFl
        have hFl2 : ¬ (rt key = none ∧ usesAmbientSlot key ⟨n, second, cap⟩) := hFl
        rw [ite_eq_right hFl, ite_eq_right hFl1, ite_eq_right hFl2]; exact .sub_and_open
  · intro _ rt n first second cap c₂ _
    dsimp only [substSemToSlot, substClosureToSlot]
    by_cases hPl : canPlaceAt key slot argument rt ⟨n, .TAnd first second, cap⟩
    · have hPl1 : canPlaceAt key slot argument rt ⟨n, first, cap⟩ := hPl
      have hPl2 : canPlaceAt key slot argument rt ⟨n, second, cap⟩ := hPl
      rw [ite_eq_left hPl, ite_eq_left hPl1, ite_eq_left hPl2]; exact .sub_and_close
    · have hPl1 : ¬ canPlaceAt key slot argument rt ⟨n, first, cap⟩ := hPl
      have hPl2 : ¬ canPlaceAt key slot argument rt ⟨n, second, cap⟩ := hPl
      rw [ite_eq_right hPl, ite_eq_right hPl1, ite_eq_right hPl2]
      by_cases hFl : rt key = none ∧ usesAmbientSlot key ⟨n, .TAnd first second, cap⟩
      · have hFl1 : rt key = none ∧ usesAmbientSlot key ⟨n, first, cap⟩ := hFl
        have hFl2 : rt key = none ∧ usesAmbientSlot key ⟨n, second, cap⟩ := hFl
        rw [ite_eq_left hFl, ite_eq_left hFl1, ite_eq_left hFl2]; exact .sub_and_close
      · have hFl1 : ¬ (rt key = none ∧ usesAmbientSlot key ⟨n, first, cap⟩) := hFl
        have hFl2 : ¬ (rt key = none ∧ usesAmbientSlot key ⟨n, second, cap⟩) := hFl
        rw [ite_eq_right hFl, ite_eq_right hFl1, ite_eq_right hFl2]; exact .sub_and_close
  · intro _ rt n first second cap c₂ _
    dsimp only [substSemToSlot, substClosureToSlot]
    by_cases hPl : canPlaceAt key slot argument rt ⟨n, .TOr first second, cap⟩
    · have hPl1 : canPlaceAt key slot argument rt ⟨n, first, cap⟩ := hPl
      have hPl2 : canPlaceAt key slot argument rt ⟨n, second, cap⟩ := hPl
      rw [ite_eq_left hPl, ite_eq_left hPl1, ite_eq_left hPl2]; exact .sub_or_open
    · have hPl1 : ¬ canPlaceAt key slot argument rt ⟨n, first, cap⟩ := hPl
      have hPl2 : ¬ canPlaceAt key slot argument rt ⟨n, second, cap⟩ := hPl
      rw [ite_eq_right hPl, ite_eq_right hPl1, ite_eq_right hPl2]
      by_cases hFl : rt key = none ∧ usesAmbientSlot key ⟨n, .TOr first second, cap⟩
      · have hFl1 : rt key = none ∧ usesAmbientSlot key ⟨n, first, cap⟩ := hFl
        have hFl2 : rt key = none ∧ usesAmbientSlot key ⟨n, second, cap⟩ := hFl
        rw [ite_eq_left hFl, ite_eq_left hFl1, ite_eq_left hFl2]; exact .sub_or_open
      · have hFl1 : ¬ (rt key = none ∧ usesAmbientSlot key ⟨n, first, cap⟩) := hFl
        have hFl2 : ¬ (rt key = none ∧ usesAmbientSlot key ⟨n, second, cap⟩) := hFl
        rw [ite_eq_right hFl, ite_eq_right hFl1, ite_eq_right hFl2]; exact .sub_or_open
  · intro _ rt n first second cap c₂ _
    dsimp only [substSemToSlot, substClosureToSlot]
    by_cases hPl : canPlaceAt key slot argument rt ⟨n, .TOr first second, cap⟩
    · have hPl1 : canPlaceAt key slot argument rt ⟨n, first, cap⟩ := hPl
      have hPl2 : canPlaceAt key slot argument rt ⟨n, second, cap⟩ := hPl
      rw [ite_eq_left hPl, ite_eq_left hPl1, ite_eq_left hPl2]; exact .sub_or_close
    · have hPl1 : ¬ canPlaceAt key slot argument rt ⟨n, first, cap⟩ := hPl
      have hPl2 : ¬ canPlaceAt key slot argument rt ⟨n, second, cap⟩ := hPl
      rw [ite_eq_right hPl, ite_eq_right hPl1, ite_eq_right hPl2]
      by_cases hFl : rt key = none ∧ usesAmbientSlot key ⟨n, .TOr first second, cap⟩
      · have hFl1 : rt key = none ∧ usesAmbientSlot key ⟨n, first, cap⟩ := hFl
        have hFl2 : rt key = none ∧ usesAmbientSlot key ⟨n, second, cap⟩ := hFl
        rw [ite_eq_left hFl, ite_eq_left hFl1, ite_eq_left hFl2]; exact .sub_or_close
      · have hFl1 : ¬ (rt key = none ∧ usesAmbientSlot key ⟨n, first, cap⟩) := hFl
        have hFl2 : ¬ (rt key = none ∧ usesAmbientSlot key ⟨n, second, cap⟩) := hFl
        rw [ite_eq_right hFl, ite_eq_right hFl1, ite_eq_right hFl2]; exact .sub_or_close
  · intro _ l a b c₂ _; exact .sub_or_elim _ _ _
  · intro _ rt₁ rt₂ n₁ n₂ i₁ i₂ cap₁ cap₂ _ _ carrier₁ carrier₂ u₁ u₂ ls rs lo ro _ ih c₂ m
    rw [substSelection, substSelection]
    have hSame := ih m
    have hL := substPureUnshadowed rt₁ (.ref carrier₁ u₁) cap₁ i₁ (ls ▸ underIndexLe u₁ rfl) lo
    have hR := substPureUnshadowed rt₂ (.ref carrier₂ u₂) cap₂ i₂ (rs ▸ underIndexLe u₂ rfl) ro
    have hSame' : SameBinding c₂ i₁ i₂ (substPure ⟨rt₁, n₁, .ref carrier₁ u₁, cap₁⟩).runtime
        (substPure ⟨rt₂, n₂, .ref carrier₂ u₂, cap₂⟩).runtime := by
      cases hSame with
      | hypothetical lu ru b => exact .hypothetical (hL.2.trans lu) (hR.2.trans ru) b
      | runtime lf rf => exact .runtime (hL.2.trans lf) (hR.2.trans rf)
      | unbound lu ru nc => exact .unbound (hL.2.trans lu) (hR.2.trans ru) nc
    exact .sub_refl_sel ls rs hL.1 hR.1 hSame'
  · intro _ rt₁ rt₂ n₁ n₂ cap₁ cap₂ left right lnm rnm c₂ _
    rw [substSelection, substSelection]
    exact .sub_refl_sel_val lnm rnm
  · intro _ pure mem _ ih c₂ m
    rw [substSelection, substMemberHi]
    have hHas := ih m
    rw [substMemberAs] at hHas
    exact .sub_sel1 hHas
  · intro _ pure mem _ ih c₂ m
    rw [substSelection, substMemberLo]
    have hHas := ih m
    rw [substMemberAs] at hHas
    exact .sub_sel2 hHas
  · intro _ l r _ _ ihL ihU c₂ m
    rw [substMemberAs, substMemberAs]
    have lo := ihL m; rw [substMemberLo, substMemberLo] at lo
    have hi := ihU m; rw [substMemberHi, substMemberHi] at hi
    exact .sub_mem lo hi
  · intro _ l r first second target _ _ _ _ ih₁ ih₂ ihL ihU c₂ m
    rw [substMemberAs]
    have h₁ := ih₁ m; rw [substMemberAs] at h₁
    have h₂ := ih₂ m; rw [substMemberAs] at h₂
    have hL := ihL m; simp only [substSemToSlot, substMemberLo] at hL
    have hU := ihU m; simp only [substSemToSlot, substMemberHi] at hU
    exact .sub_mem_meet h₁ h₂ hL hU
  · intro _ l r excluded _ _ ihIn ihOut c₂ m
    rw [substFnAsType, substFnAsType]
    have hIn := ihIn m; rw [substFnInput, substFnInput] at hIn
    refine .sub_all (key :: slot :: (excluded ++ bindingKeys c₂ ++ bindingKeys l.runtime ++ bindingKeys r.runtime)) hIn
      (λ fresh avail _ _ => ?_)
    simp only [List.mem_cons, List.mem_append, not_or] at avail
    obtain ⟨neKey, neSlot, ⟨⟨⟨notEx, notC2⟩, notL⟩, notR⟩⟩ := avail
    have hOut := ihOut fresh notEx (bindingKeysNone notL) (bindingKeysNone notR)
      (stepMatch m fresh r.inputType neKey (bindingKeysNone notC2))
    rw [substFnInput, substFnOpen l fresh neKey neSlot, substFnOpen r fresh neKey neSlot] at hOut
    exact hOut
  · intro _ l r target excluded _ _ _ ihL ihR ihOut c₂ m
    simp only [substSemToSlot, substFnAsType]
    have hL := ihL m; rw [substFnInput, substFnInput] at hL
    have hR := ihR m; rw [substFnInput, substFnInput] at hR
    refine .sub_fn_meet (key :: slot :: (excluded ++ bindingKeys c₂ ++ bindingKeys l.runtime ++
      bindingKeys r.runtime ++ bindingKeys target.runtime)) hL hR (λ fresh avail _ _ _ => ?_)
    simp only [List.mem_cons, List.mem_append, not_or] at avail
    obtain ⟨neKey, neSlot, ⟨⟨⟨⟨notEx, notC2⟩, notL⟩, notR⟩, notT⟩⟩ := avail
    have hOut := ihOut fresh notEx (bindingKeysNone notL) (bindingKeysNone notR) (bindingKeysNone notT)
      (stepMatch m fresh target.inputType neKey (bindingKeysNone notC2))
    simp only [substSemToSlot, substFnInput, substFnOpen l fresh neKey neSlot,
      substFnOpen r fresh neKey neSlot, substFnOpen target fresh neKey neSlot] at hOut
    exact hOut
  · intro _ _ _ _ _ _ ih₁ ih₂ c₂ m; exact .sub_trans (ih₁ m) (ih₂ m)
  · intro _ index l r entry lu ru bound c₂ m
    by_cases eqKey : index = key
    · subst index
      exact .runtime (by rw [fillRuntimeGet, ite_eq_left rfl, lu]; rfl) (by rw [fillRuntimeGet, ite_eq_left rfl, ru]; rfl)
    · have mi := m index
      simp only [eqKey, ↓reduceIte, bound] at mi
      exact .hypothetical (by rw [fillRuntimeGet, ite_eq_right eqKey]; exact lu)
        (by rw [fillRuntimeGet, ite_eq_right eqKey]; exact ru) mi
  · intro _ li ri l r val lf rf c₂ _
    have lift : ∀ {rt : ExeBindings} {i : Nat}, rt i = some val → fillRuntime key argument rt i = some val := by
      intro rt i found
      rw [fillRuntimeGet]
      by_cases h : i = key
      · rw [ite_eq_left h, found]; rfl
      · rw [ite_eq_right h]; exact found
    exact .runtime (lift lf) (lift rf)
  · intro _ index l r lu ru nc c₂ m
    by_cases eqKey : index = key
    · subst index
      exact .runtime (by rw [fillRuntimeGet, ite_eq_left rfl, lu]; rfl) (by rw [fillRuntimeGet, ite_eq_left rfl, ru]; rfl)
    · have mi := m index
      simp only [eqKey, ↓reduceIte, nc] at mi
      exact .unbound (by rw [fillRuntimeGet, ite_eq_right eqKey]; exact lu)
        (by rw [fillRuntimeGet, ite_eq_right eqKey]; exact ru) mi
  · intro _ rt n cap body c₂ _
    dsimp only [substPure, substSemToSlot, substClosureToSlot]
    by_cases hPl : canPlaceAt key slot argument rt ⟨n, .TTop, cap⟩
    · have hPl' : canPlaceAt key slot argument rt ⟨n, .TOnlyMember body body, cap⟩ := hPl
      simp only [ite_eq_left hPl, ite_eq_left hPl']; exact .has_mem body
    · have hPl' : ¬ canPlaceAt key slot argument rt ⟨n, .TOnlyMember body body, cap⟩ := hPl
      simp only [ite_eq_right hPl, ite_eq_right hPl']
      by_cases hFl : rt key = none ∧ usesAmbientSlot key ⟨n, .TTop, cap⟩
      · have hFl' : rt key = none ∧ usesAmbientSlot key ⟨n, .TOnlyMember body body, cap⟩ := hFl
        simp only [ite_eq_left hFl, ite_eq_left hFl']; exact .has_mem body
      · have hFl' : ¬ (rt key = none ∧ usesAmbientSlot key ⟨n, .TOnlyMember body body, cap⟩) := hFl
        simp only [ite_eq_right hFl, ite_eq_right hFl']; exact .has_mem body
  · intro _ rt n cap index entry _ carrier under s u nr found c₂ m
    have hL := substPureUnshadowed rt (.ref carrier under) cap index (s ▸ underIndexLe under rfl) u
    by_cases eqKey : index = key
    · rw [eqKey] at s u nr found hL
      have mk := m key
      simp only [↓reduceIte] at mk
      have hRtFound : (substPure ⟨rt, n, .ref carrier under, cap⟩).runtime key = some argument := by
        rw [hL.2, fillRuntimeGet, ite_eq_left rfl, nr]; rfl
      exact .has_sub (.has_runtime s hL.1 hRtFound argTyped argClosed) (mk.2 entry found)
    · have mi := m index
      simp only [eqKey, ↓reduceIte, found] at mi
      have hRtNone : (substPure ⟨rt, n, .ref carrier under, cap⟩).runtime index = none := by
        rw [hL.2, fillRuntimeGet, ite_eq_right eqKey]; exact nr
      exact .has_var s hL.1 hRtNone mi
  · intro _ rt n m cap cap' index _ carrier under body s exact' found c₂ _
    let entry : CompilerTyp := ⟨m, .TOnlyMember body body, cap'⟩
    let c : CompilerTyp := ⟨n, .TTop, cap⟩
    have aliasSub : ∀ {rt₁ rt₂ : ExeBindings} {a : Nat}
        (_isAl : entry = CompilerTyp.memberAlias a) (_same : rt₁ a = rt₂ a),
        Sub c₂ (.closure rt₁ entry) (.closure rt₂ entry) := by
      intro rt₁ rt₂ a isAl same
      rw [isAl]
      let loM : MemberType := ⟨rt₁, uncaptured (.TOnlySelection (.ref (P' := SerialParams a) .only .same)),
        .TOnlySelection (.ref (P' := SerialParams a) .only .same)⟩
      let hiM : MemberType := ⟨rt₂, uncaptured (.TOnlySelection (.ref (P' := SerialParams a) .only .same)),
        .TOnlySelection (.ref (P' := SerialParams a) .only .same)⟩
      exact .sub_mem (left := loM) (right := hiM)
        (.sub_refl_sel rfl rfl rfl rfl (sameBindingAt same.symm c₂))
        (.sub_refl_sel rfl rfl rfl rfl (sameBindingAt same c₂))
    dsimp only [substPure]
    by_cases hPlace : canPlaceAt key slot argument rt ⟨n, .TTop, cap⟩
    · simp only [ite_eq_left hPlace]
      have hGet := replaceExactAliasGet key slot cap index
      rw [found] at hGet
      dsimp only [Option.map] at hGet
      by_cases isKeyAlias : entry = CompilerTyp.memberAlias key
      · rw [ite_eq_left isKeyAlias] at hGet
        have hHas : Has c₂ ⟨rt.set slot argument, n, .ref carrier under, replaceExactAlias key slot cap⟩
            (.closure (rt.set slot argument) (CompilerTyp.memberAlias slot)) :=
          .has_cap s .empty hGet
        have hTarget : substSemToSlot key slot argument (.closure rt entry) =
            .closure (rt.set key argument) (CompilerTyp.memberAlias key) := by
          rw [isKeyAlias]
          dsimp only [substSemToSlot, substClosureToSlot]
          have noPl : ¬ canPlaceAt key slot argument rt (CompilerTyp.memberAlias key) :=
            λ p => p.2.2.1 ⟨Nat.le_refl _, rfl⟩
          rw [ite_eq_right noPl, ite_eq_left ⟨hPlace.2.1, .inl ⟨Nat.le_refl _, rfl⟩⟩]
        rw [hTarget]
        let loMem : MemberType := ⟨rt.set slot argument,
          uncaptured (.TOnlySelection (.ref (P' := SerialParams slot) .only .same)),
          .TOnlySelection (.ref (P' := SerialParams slot) .only .same)⟩
        let hiMem : MemberType := ⟨rt.set key argument,
          uncaptured (.TOnlySelection (.ref (P' := SerialParams key) .only .same)),
          .TOnlySelection (.ref (P' := SerialParams key) .only .same)⟩
        exact .has_sub hHas (.sub_mem (left := loMem) (right := hiMem)
          (.sub_refl_sel (leftIndex := key) (rightIndex := slot) rfl rfl rfl rfl
            (.runtime (value := argument) (by simp [NatBindings.get]) (by simp [NatBindings.get])))
          (.sub_refl_sel (leftIndex := slot) (rightIndex := key) rfl rfl rfl rfl
            (.runtime (value := argument) (by simp [NatBindings.get]) (by simp [NatBindings.get]))))
      · rw [ite_eq_right isKeyAlias] at hGet
        have hHas : Has c₂ ⟨rt.set slot argument, n, .ref carrier under, replaceExactAlias key slot cap⟩
            (.closure (rt.set slot argument) entry) :=
          .has_cap s exact' hGet
        have hRtSlotAgree : ∀ (idx : Nat),
            (rt slot = some argument ∨ idx ≠ slot) → (rt.set slot argument) idx = rt idx := by
          intro idx ok
          rcases ok with hasSlot | neSlot
          · by_cases eqS : slot = idx
            · subst idx; simp [NatBindings.get, hasSlot]
            · simp [NatBindings.get, eqS]
          · simp [NatBindings.get, Ne.symm neSlot]
        rcases capturesLookupNoNonAlias found hPlace.2.2.2.2.1 with isAl | noKeyEntry
        · have neKey : entry.n ≠ key := λ eq => isKeyAlias (eq ▸ isAl)
          have noPlEntry : ¬ canPlaceAt key slot argument rt entry := by
            intro p
            have hp : canPlaceAt key slot argument rt ⟨m, .TOnlyMember body body, cap'⟩ := p
            rw [isAl] at hp
            exact hp.2.2.2.1
          have hSlotOk : rt slot = some argument ∨ entry.n ≠ slot := by
            rcases hPlace.2.2.2.2.2 with hasS | ⟨_, noUseS⟩
            · exact .inl hasS
            · rcases capturesLookupNoUse found (λ h => noUseS (.inr h)) with ⟨_, neS⟩ | noS
              · exact .inr neS
              · exact .inr (λ eq => noS (.inl ⟨eq ▸ Nat.le_refl _, by rw [isAl]; rfl⟩))
          have hEqRt : (rt.set slot argument) entry.n = rt entry.n := hRtSlotAgree entry.n hSlotOk
          refine .has_sub hHas ?_
          dsimp only [substSemToSlot, substClosureToSlot]
          rw [ite_eq_right noPlEntry]
          by_cases hFlE : rt key = none ∧ usesAmbientSlot key entry
          · rw [ite_eq_left hFlE]
            exact aliasSub isAl (hEqRt.trans (by rw [NatBindings.get, ite_eq_right (Ne.symm neKey)]))
          · rw [ite_eq_right hFlE]
            exact aliasSub isAl hEqRt
        · have noPlEntry : ¬ canPlaceAt key slot argument rt entry :=
            λ p => noKeyEntry (.inr (capturesUseSlotSplit.mpr (.inl p.2.2.2.1)))
          have hNoFlE : ¬ (rt key = none ∧ usesAmbientSlot key entry) := λ h => noKeyEntry h.2
          have hTarget : substSemToSlot key slot argument (.closure rt entry) = .closure rt entry := by
            dsimp only [substSemToSlot, substClosureToSlot]
            rw [ite_eq_right noPlEntry, ite_eq_right hNoFlE]
          rw [hTarget]
          rcases hPlace.2.2.2.2.2 with hasS | ⟨_, noUseS⟩
          · exact .has_sub hHas (subExactRtExt (compiled := entry) exact' (λ idx => hRtSlotAgree idx (.inl hasS)) true)
          · rcases capturesLookupNoUse found (λ h => noUseS (.inr h)) with ⟨isAl, neS⟩ | noSlotEntry
            · exact .has_sub hHas (aliasSub isAl (hRtSlotAgree entry.n (.inr neS)))
            · exact .has_sub hHas (subExactAvoidKey (compiled := entry) exact' noSlotEntry
                (λ idx neS => hRtSlotAgree idx (.inr neS)) true)
    · simp only [ite_eq_right hPlace]
      by_cases hFill : rt key = none ∧ usesAmbientSlot key ⟨n, .TTop, cap⟩
      · simp only [ite_eq_left hFill]
        have hHas : Has c₂ ⟨rt.set key argument, n, .ref carrier under, cap⟩ (.closure (rt.set key argument) entry) :=
          .has_cap s exact' found
        dsimp only [substSemToSlot, substClosureToSlot]
        by_cases hPlE : canPlaceAt key slot argument rt entry
        · rw [ite_eq_left hPlE]
          exact .has_sub hHas (subExactRelocate (compiled := entry) exact' hPlE true)
        · rw [ite_eq_right hPlE]
          by_cases hFlE : rt key = none ∧ usesAmbientSlot key entry
          · rw [ite_eq_left hFlE]; exact hHas
          · rw [ite_eq_right hFlE]
            exact .has_sub hHas (subExactAvoidKey (compiled := entry) exact' (λ u => hFlE ⟨hFill.1, u⟩)
              (λ idx neK => by simp [NatBindings.get, Ne.symm neK]) true)
      · rw [ite_eq_right hFill]
        have hHas : Has c₂ ⟨rt, n, .ref carrier under, cap⟩ (.closure rt entry) := .has_cap s exact' found
        by_cases hRtKey : rt key = none
        · have noUseC : ¬ usesAmbientSlot key c := λ u => hFill ⟨hRtKey, u⟩
          rcases capturesLookupNoUse found (λ h => noUseC (.inr h)) with ⟨isAl, neKey⟩ | noUseE
          · have noPlE : ¬ canPlaceAt key slot argument rt entry := by
              intro p
              have hp : canPlaceAt key slot argument rt ⟨m, .TOnlyMember body body, cap'⟩ := p
              rw [isAl] at hp
              exact hp.2.2.2.1
            dsimp only [substSemToSlot, substClosureToSlot]
            rw [ite_eq_right noPlE]
            by_cases hFlE : rt key = none ∧ usesAmbientSlot key entry
            · rw [ite_eq_left hFlE]
              exact .has_sub hHas (aliasSub isAl (by rw [NatBindings.get, ite_eq_right (Ne.symm neKey)]))
            · rw [ite_eq_right hFlE]; exact hHas
          · have noPlE : ¬ canPlaceAt key slot argument rt entry :=
              λ p => noUseE (.inr (capturesUseSlotSplit.mpr (.inl p.2.2.2.1)))
            have hNoFlE : ¬ (rt key = none ∧ usesAmbientSlot key entry) := λ h => noUseE h.2
            dsimp only [substSemToSlot, substClosureToSlot]
            rw [ite_eq_right noPlE, ite_eq_right hNoFlE]; exact hHas
        · have noPlE : ¬ canPlaceAt key slot argument rt entry := λ p => hRtKey p.2.1
          have hNoFlE : ¬ (rt key = none ∧ usesAmbientSlot key entry) := λ h => hRtKey h.1
          dsimp only [substSemToSlot, substClosureToSlot]
          rw [ite_eq_right noPlE, ite_eq_right hNoFlE]; exact hHas
  · intro _ rt n cap index val ty _ carrier under s u found valTyped cl _ c₂ _
    have hL := substPureUnshadowed rt (.ref carrier under) cap index (s ▸ underIndexLe under rfl) u
    have hFound' : (substPure ⟨rt, n, .ref carrier under, cap⟩).runtime index = some val := by
      rw [hL.2, fillRuntimeGet]
      by_cases h : index = key
      · rw [ite_eq_left h, found]; rfl
      · rw [ite_eq_right h]; exact found
    exact .has_sub (.has_runtime s hL.1 hFound' valTyped cl) (closedCompat cl c₂ true)
  · intro _ _ _ _ _ _ ihH ihS c₂ m; exact .has_sub (ihH m) (ihS m)
  all_goals intros; exact trivial

/-- Every closure in a semantic type has exact captures. -/
private def semExact (ty : SemTyp) : Prop :=
  match ty with
  | .closure _ compiled => exactCaptures compiled
  | .meet left right
  | .join left right => semExact left ∧ semExact right

/-- Subtyping is reflexive on any semantic type whose closures all have exact captures. -/
private theorem subReflExact {context ty} (exact : semExact ty) : Sub context ty ty := by
  induction ty with
  | closure runtime compiled => exact subExactRtExt exact (λ _ => rfl) true
  | meet left right leftIH rightIH => exact .sub_and2 (.sub_and11 (leftIH exact.1)) (.sub_and12 (rightIH exact.2))
  | join left right leftIH rightIH => exact .sub_or1 (.sub_or21 (leftIH exact.1)) (.sub_or22 (rightIH exact.2))

/-- Lookup of `CompilerTyp.without` removes the target key and preserves every other key. -/
private theorem compilerWithoutGet (entries : NatBindings CompilerTyp) (target index : Nat) :
    CompilerTyp.without entries target index = if index = target then none else entries index := by
  induction entries with
  | empty => simp [CompilerTyp.without, NatBindings.get]
  | set prev key val ih =>
    dsimp only [CompilerTyp.without]
    by_cases eqT : key = target
    · simp only [eqT, beq_self_eq_true, ↓reduceIte]
      rw [ih]
      by_cases eqI : index = target
      · simp [eqI]
      · simp [NatBindings.get, eqI, Ne.symm eqI]
    · have beqF : (key == target) = false := beq_false_of_ne eqT
      simp only [beqF, Bool.false_eq_true, ↓reduceIte]
      by_cases eqK : key = index
      · subst index
        simp [NatBindings.get, eqT]
      · rw [NatBindings.get, ite_eq_right eqK, ih, NatBindings.get, ite_eq_right eqK]

/-- Removing a key from exact captures keeps them exact. -/
private theorem exactWithout {entries target} (exact : ExactCapturesBindings entries) :
    ExactCapturesBindings (CompilerTyp.without entries target) := by
  induction exact with
  | empty => exact .empty
  | @set prev key _ _ _ _ innerExact prevIH _ =>
    dsimp only [CompilerTyp.without]
    split
    · exact prevIH
    · exact .set prevIH innerExact

/-- Removing a key never increases `CompilerTyp.bindingIndex`. -/
private theorem compilerWithoutBindingIndexLe (entries : NatBindings CompilerTyp) (target : Nat) :
    CompilerTyp.bindingIndex (CompilerTyp.without entries target) ≤ CompilerTyp.bindingIndex entries := by
  induction entries with
  | empty => exact Nat.le_refl _
  | set prev key entry ih =>
    dsimp only [CompilerTyp.without]
    rw [CompilerTyp.bindingIndex]
    split
    · exact Nat.le_trans ih (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    · rw [CompilerTyp.bindingIndex]
      exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
        Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
          Nat.le_trans ih (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩⟩

/-- Invert typing of a runtime-bound reference to extract a closed scoped base type for its stored value. -/
private theorem refBaseTyping {runtime context} {source : Parameters} {carrier}
    {under : source.Under (SerialParams n)} {value ty}
    (typed : HasType runtime context (.pure (.ref carrier under)) ty)
    (found : runtime under.sourceIndex.down = some value) :
    ∃ base, HasType value.captured .empty value.value.asTrm base ∧ semScoped .empty base ∧ Sub context base ty := by
  have aux : ∀ (src : Parameters) (car : src.TRef) (u : src.Under (SerialParams n)) (v : ExeVal)
      (_eq : (.pure (.ref carrier under) : Trm n) = .pure (.ref car u)) (_f : runtime u.sourceIndex.down = some v),
      ∃ base, HasType v.captured .empty v.value.asTrm base ∧ semScoped .empty base ∧ Sub context base ty := by
    apply HasType.rec
      (motive_1 := λ _ _ _ _ => True)
      (motive_2 := λ _ _ _ _ _ _ => True)
      (motive_3 := λ _ _ _ _ => True)
      (motive_4 := λ _ _ _ _ _ _ _ _ => True)
      (motive_5 := λ r c {lvl} t ty _ =>
        ∀ (src : Parameters) (car : src.TRef) (u : src.Under (SerialParams lvl)) (v : ExeVal)
          (_eq : t = .pure (.ref car u)) (_f : r u.sourceIndex.down = some v),
          ∃ base, HasType v.captured .empty v.value.asTrm base ∧ semScoped .empty base ∧ Sub c base ty)
      (t := typed)
    case typing_var =>
      intro _ _ _ _ _ _ _ noRt _ _ _ _ _ eq f
      cases Pre.AST.pure.inj eq
      rw [noRt] at f; cases f
    case typing_runtime =>
      intro _ _ _ _ _ _ _ _ f₁ valT cl _ _ _ _ _ eq f₂
      cases Pre.AST.pure.inj eq
      cases Option.some.inj (f₁.symm.trans f₂)
      have hExact : ∀ {s : SemTyp}, semScoped .empty s → semExact s := by
        intro s
        induction s with
        | closure _ _ => intro sc; exact capScopedExact sc.1
        | meet _ _ lIH rIH => intro sc; exact ⟨lIH sc.1, rIH sc.2⟩
        | join _ _ lIH rIH => intro sc; exact ⟨lIH sc.1, rIH sc.2⟩
      exact ⟨_, valT, cl, subReflExact (hExact cl)⟩
    case typing_and =>
      intro _ _ _ _ _ _ _ _ ihL ihR src car u v eq f
      obtain ⟨b₁, t₁, c₁, s₁⟩ := ihL src car u v eq f
      obtain ⟨b₂, t₂, c₂, s₂⟩ := ihR src car u v eq f
      exact ⟨.meet b₁ b₂, .typing_and t₁ t₂, ⟨c₁, c₂⟩, .sub_and2 (.sub_and11 s₁) (.sub_and12 s₂)⟩
    case typing_sub =>
      intro _ _ _ _ _ _ _ sub ih _ src car u v eq f
      obtain ⟨b, bt, bc, bs⟩ := ih src car u v eq f
      exact ⟨b, bt, bc, .sub_trans bs sub⟩
    all_goals first
    | exact True.intro
    | intros; exact True.intro
    | intros; rename_i eq _; cases eq
  exact aux source carrier under value rfl found

/-- Invert closed value typing to extract a closed scoped base type beneath `ty`. -/
private theorem valueBaseTyping {runtime ty} {value : Val n}
    (typed : HasType runtime .empty value.asTrm ty) :
    ∃ base, HasType runtime .empty value.asTrm base ∧ semScoped .empty base ∧ Sub .empty base ty := by
  have aux : ∀ (_cl : (.empty : NatBindings SemTyp) = .empty) (v : Val n) (_eq : value.asTrm = v.asTrm),
      ∃ base, HasType runtime .empty v.asTrm base ∧ semScoped .empty base ∧ Sub .empty base ty := by
    apply HasType.rec
      (motive_1 := λ _ _ _ _ => True)
      (motive_2 := λ _ _ _ _ _ _ => True)
      (motive_3 := λ _ _ _ _ => True)
      (motive_4 := λ _ _ _ _ _ _ _ _ => True)
      (motive_5 := λ r c {lvl} t ty _ =>
        ∀ (_cl : c = .empty) (v : Val lvl) (_eq : t = v.asTrm),
          ∃ base, HasType r .empty v.asTrm base ∧ semScoped .empty base ∧ Sub .empty base ty)
      (t := typed)
    case typing_lit =>
      intro r _ _ repr cl _ eq
      cases Pre.AST.pure.inj eq
      exact ⟨_, .typing_lit repr, ⟨.empty, .lit⟩, .sub_lit⟩
    case typing_mem =>
      intro r _ _ body inSc cl _ eq
      subst cl; cases Pre.AST.pure.inj eq
      exact ⟨_, .typing_mem body inSc, ⟨.empty, .member inSc inSc⟩,
        subExactRtExt (compiled := uncaptured (.TOnlyMember body body)) .empty (λ _ => rfl) true⟩
    case typing_fn =>
      intro r _ _ input body output inSc outSc bodyT _ cl _ eq
      subst cl; cases Pre.AST.pure.inj eq
      exact ⟨_, .typing_fn inSc outSc bodyT, ⟨.empty, .fn inSc outSc⟩,
        subExactRtExt (compiled := uncaptured (.TFn input output)) .empty (λ _ => rfl) true⟩
    case typing_primitive =>
      intro r _ _ output op outSc cl _ eq
      subst cl; cases Pre.AST.pure.inj eq
      exact ⟨_, .typing_primitive output op outSc, ⟨.empty, .fn .lit outSc⟩,
        subExactRtExt (compiled := uncaptured (.TFn .TLit output)) .empty (λ _ => rfl) true⟩
    case typing_and =>
      intro _ _ _ _ _ _ _ _ ihL ihR cl v eq
      obtain ⟨b₁, t₁, c₁, s₁⟩ := ihL cl v eq
      obtain ⟨b₂, t₂, c₂, s₂⟩ := ihR cl v eq
      exact ⟨.meet b₁ b₂, .typing_and t₁ t₂, ⟨c₁, c₂⟩, .sub_and2 (.sub_and11 s₁) (.sub_and12 s₂)⟩
    case typing_sub =>
      intro _ _ _ _ _ _ _ sub ih _ cl v eq
      subst cl
      obtain ⟨b, bt, bc, bs⟩ := ih rfl v eq
      exact ⟨b, bt, bc, .sub_trans bs sub⟩
    all_goals first
    | exact True.intro
    | intros; exact True.intro
    | intros; rename_i eq; cases eq
  exact aux rfl value rfl

/-- Insert `key ↦ argument` at the bottom of a runtime if `key` is unbound, commuting with outer distinct insertions and removals. -/
private def fillRt (key : Nat) (argument : ExeVal) (runtime : ExeBindings) : ExeBindings :=
  match runtime with
  | .empty => (.empty : ExeBindings).set key argument
  | .set previous index value =>
    if index = key then .set previous index value else (fillRt key argument previous).set index value

/-- Pointwise lookup of `fillRt` agrees with `fillRuntime`. -/
private theorem fillRtGet (key : Nat) (argument : ExeVal) (runtime : ExeBindings) (index : Nat) :
    fillRt key argument runtime index = fillRuntime key argument runtime index := by
  induction runtime with
  | empty =>
    rw [fillRt, fillRuntimeGet]
    by_cases h : index = key
    · subst index; simp [NatBindings.get]
    · simp [NatBindings.get, h, Ne.symm h]
  | set prev idx val ih =>
    dsimp only [fillRt]
    by_cases eqK : idx = key
    · subst idx
      rw [ite_eq_left rfl, fillRuntimeGet]
      by_cases eqI : index = key
      · subst index; simp [NatBindings.get]
      · simp [NatBindings.get, eqI, Ne.symm eqI]
    · rw [ite_eq_right eqK]
      by_cases eqI : idx = index
      · subst index
        rw [NatBindings.get, ite_eq_left rfl, fillRuntimeGet, ite_eq_right eqK, NatBindings.get, ite_eq_left rfl]
      · rw [NatBindings.get, ite_eq_right eqI, ih, fillRuntimeGet, fillRuntimeGet]
        by_cases eqIK : index = key
        · subst index; rw [ite_eq_left rfl, ite_eq_left rfl, NatBindings.get, ite_eq_right eqK]
        · rw [ite_eq_right eqIK, ite_eq_right eqIK, NatBindings.get, ite_eq_right eqI]

/-- `fillRt` commutes with `NatBindings.without` on any distinct key. -/
private theorem fillRtWithoutNe {key target} (different : target ≠ key) (argument : ExeVal)
    (runtime : ExeBindings) :
    fillRt key argument (runtime.without target) = (fillRt key argument runtime).without target := by
  induction runtime with
  | empty =>
    simp [fillRt, NatBindings.without, beq_false_of_ne (Ne.symm different)]
  | set prev idx val ih =>
    dsimp only [NatBindings.without, fillRt]
    by_cases eqT : idx = target
    · subst idx
      simp only [beq_self_eq_true, ↓reduceIte, ite_eq_right different, NatBindings.without]
      exact ih
    · have beqF : (idx == target) = false := beq_false_of_ne eqT
      simp only [beqF]
      by_cases eqK : idx = key
      · subst idx
        simp [fillRt, NatBindings.without, beqF]
      · simp [fillRt, NatBindings.without, eqK, beqF, ih]

/-- Predicate characterizing exact member entries with exact nested captures. -/
private def isExactMember (entry : CompilerTyp) : Prop :=
  ∃ (m : Nat) (body : Typ m) (cap : NatBindings CompilerTyp),
    entry = ⟨m, .TOnlyMember body body, cap⟩ ∧ ExactCapturesBindings cap

/-- Remove all non-exact entries from a capture map so the result satisfies `ExactCapturesBindings`. -/
private noncomputable def sanitizeCap (entries : NatBindings CompilerTyp) : NatBindings CompilerTyp :=
  match entries with
  | .empty => .empty
  | .set previous index entry =>
    @ite _ (isExactMember entry) (Classical.propDecidable _)
      ((sanitizeCap previous).set index entry)
      (CompilerTyp.without (sanitizeCap previous) index)

/-- Every sanitized capture map satisfies `ExactCapturesBindings`. -/
private theorem sanitizeCapExact (entries : NatBindings CompilerTyp) :
    ExactCapturesBindings (sanitizeCap entries) := by
  induction entries with
  | empty => exact .empty
  | set prev idx entry ih =>
    dsimp only [sanitizeCap]
    by_cases h : isExactMember entry
    · rw [ite_eq_left h]
      obtain ⟨m, body, cap, rfl, ex⟩ := h
      exact .set ih ex
    · rw [ite_eq_right h]
      exact exactWithout ih

/-- Sanitizing an already exact capture map leaves it unchanged. -/
private theorem sanitizeCapExactId {entries} (exact : ExactCapturesBindings entries) :
    sanitizeCap entries = entries := by
  induction exact with
  | empty => rfl
  | @set prev idx m cap body _ innerExact prevIH _ =>
    dsimp only [sanitizeCap]
    have h : isExactMember ⟨m, .TOnlyMember body body, cap⟩ := ⟨m, body, cap, rfl, innerExact⟩
    rw [ite_eq_left h, prevIH]

/-- Lookup in `sanitizeCap` retains exact entries and clears non-exact ones. -/
private theorem sanitizeCapGet (entries : NatBindings CompilerTyp) (index : Nat) :
    sanitizeCap entries index =
      match entries index with
      | none => none
      | some entry => @ite _ (isExactMember entry) (Classical.propDecidable _) (some entry) none := by
  induction entries with
  | empty => rfl
  | set prev key entry ih =>
    dsimp only [sanitizeCap]
    by_cases same : key = index
    · subst index
      by_cases h : isExactMember entry
      · simp only [ite_eq_left h, NatBindings.get, ↓reduceIte]
      · simp only [ite_eq_right h, compilerWithoutGet, ↓reduceIte, NatBindings.get]
    · by_cases h : isExactMember entry
      · rw [ite_eq_left h, NatBindings.get, ite_eq_right same, ih, NatBindings.get, ite_eq_right same]
      · rw [ite_eq_right h, compilerWithoutGet, ite_eq_right (Ne.symm same), ih, NatBindings.get, ite_eq_right same]

/-- Sanitizing captures never increases `CompilerTyp.bindingIndex`. -/
private theorem sanitizeCapBindingIndexLe (entries : NatBindings CompilerTyp) :
    CompilerTyp.bindingIndex (sanitizeCap entries) ≤ CompilerTyp.bindingIndex entries := by
  induction entries with
  | empty => exact Nat.le_refl _
  | set prev key entry ih =>
    dsimp only [sanitizeCap]
    rw [CompilerTyp.bindingIndex]
    by_cases h : isExactMember entry
    · rw [ite_eq_left h, CompilerTyp.bindingIndex]
      exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
        Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
          Nat.le_trans ih (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩⟩
    · rw [ite_eq_right h]
      exact Nat.le_trans (compilerWithoutBindingIndexLe _ _)
        (Nat.le_trans ih (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

/-- Replace references shadowed by non-exact captures at or below `boundAbove` with an inert literal selection. -/
private noncomputable def sanitizeTyp (captures : NatBindings CompilerTyp) (boundAbove : Nat)
    {level} (node : Typ level) : Typ level :=
  match node with
  | .TTop => .TTop
  | .TBot => .TBot
  | .TLit => .TLit
  | .TAnd left right => .TAnd (sanitizeTyp captures boundAbove left) (sanitizeTyp captures boundAbove right)
  | .TOr left right => .TOr (sanitizeTyp captures boundAbove left) (sanitizeTyp captures boundAbove right)
  | .TOnlyMember lower upper => .TOnlyMember (sanitizeTyp captures boundAbove lower) (sanitizeTyp captures boundAbove upper)
  | .TFn input output =>
    .TFn (sanitizeTyp captures boundAbove input) (.mk (λ _ => sanitizeTyp captures boundAbove (output.apply .only)))
  | .TOnlySelection (.val (.onlyTypeDef body)) =>
    .TOnlySelection (.val (.onlyTypeDef (sanitizeTyp captures boundAbove body)))
  | .TOnlySelection (.val value) => .TOnlySelection (.val value)
  | .TOnlySelection (.ref carrier under) =>
    let idx := under.sourceIndex.down
    match Classical.propDecidable (idx ≤ boundAbove ∧ ∃ entry, captures idx = some entry ∧ ¬ isExactMember entry) with
    | .isTrue _ => .TOnlySelection (.val (.lit ""))
    | .isFalse _ => .TOnlySelection (.ref carrier under)
termination_by stripDepth node (λ _ => .only)
decreasing_by
  all_goals first
  | simp only [stripDepth]; omega
  | cases output; simp only [stripDepth, Pre.Binder.apply]; omega

/-- Sanitizing syntax against an exact capture map leaves it unchanged. -/
private theorem sanitizeTypExactId {captures boundAbove level} (exact : ExactCapturesBindings captures)
    (node : Typ level) : sanitizeTyp captures boundAbove node = node := by
  induction hDepth : stripDepth node (λ _ => .only) using Nat.strongRecOn generalizing level with
  | ind depth ih =>
    match node with
    | .TTop
    | .TBot
    | .TLit => rw [sanitizeTyp]
    | .TAnd l r =>
      have hl := ih _ (by rw [← hDepth]; simp only [stripDepth]; omega) l rfl
      have hr := ih _ (by rw [← hDepth]; simp only [stripDepth]; omega) r rfl
      rw [sanitizeTyp, hl, hr]
    | .TOr l r =>
      have hl := ih _ (by rw [← hDepth]; simp only [stripDepth]; omega) l rfl
      have hr := ih _ (by rw [← hDepth]; simp only [stripDepth]; omega) r rfl
      rw [sanitizeTyp, hl, hr]
    | .TOnlyMember l u =>
      have hl := ih _ (by rw [← hDepth]; simp only [stripDepth]; omega) l rfl
      have hu := ih _ (by rw [← hDepth]; simp only [stripDepth]; omega) u rfl
      rw [sanitizeTyp, hl, hu]
    | .TFn input (.mk output) =>
      have inLt : stripDepth input (λ _ => .only) < depth := by
        rw [← hDepth]; change stripDepth input (λ _ => .only) < max (stripDepth input (λ _ => .only)) (stripDepth (output .only) (λ _ => .only)) + 1; omega
      have outLt : stripDepth (output .only) (λ _ => .only) < depth := by
        rw [← hDepth]; change stripDepth (output .only) (λ _ => .only) < max (stripDepth input (λ _ => .only)) (stripDepth (output .only) (λ _ => .only)) + 1; omega
      have hIn := ih _ inLt input rfl
      have hOut := ih _ outLt (output .only) rfl
      rw [sanitizeTyp, hIn]
      dsimp only [Pre.Binder.apply, Pre.Binder.mk]
      rw [hOut]
    | .TOnlySelection (.val (.onlyTypeDef body)) =>
      have hb := ih _ (by rw [← hDepth]; simp only [stripDepth]; exact Nat.lt_succ_self _) body rfl
      rw [sanitizeTyp, hb]
    | .TOnlySelection (.val (.lit _))
    | .TOnlySelection (.val (.fn _ _))
    | .TOnlySelection (.val (.fnPrimitive _ _)) => rw [sanitizeTyp]
    | .TOnlySelection (.ref carrier under) =>
      rw [sanitizeTyp]
      cases Classical.propDecidable
          (under.sourceIndex.down ≤ boundAbove ∧ ∃ entry, captures under.sourceIndex.down = some entry ∧ ¬ isExactMember entry) with
      | isFalse _ => rfl
      | isTrue h =>
        obtain ⟨_, entry, found, bad⟩ := h
        obtain ⟨m, body, inner, rfl, innerEx⟩ := exactLookup exact found
        exact absurd ⟨m, body, inner, rfl, innerEx⟩ bad

/-- Opening a function binder commutes with `sanitizeTyp`. -/
private theorem sanitizeTypOpen (captures : NatBindings CompilerTyp) (boundAbove slot : Nat)
    {level} (node : Typ level) :
    sanitizeTyp captures boundAbove node =
      sanitizeTyp (captures.set (boundAbove + 1) (CompilerTyp.memberAlias slot)) (boundAbove + 1) node := by
  induction hDepth : stripDepth node (λ _ => .only) using Nat.strongRecOn generalizing level with
  | ind depth ih =>
    match node with
    | .TTop
    | .TBot
    | .TLit => rw [sanitizeTyp, sanitizeTyp]
    | .TAnd l r =>
      have hl := ih _ (by rw [← hDepth]; simp only [stripDepth]; omega) l rfl
      have hr := ih _ (by rw [← hDepth]; simp only [stripDepth]; omega) r rfl
      rw [sanitizeTyp, sanitizeTyp, hl, hr]
    | .TOr l r =>
      have hl := ih _ (by rw [← hDepth]; simp only [stripDepth]; omega) l rfl
      have hr := ih _ (by rw [← hDepth]; simp only [stripDepth]; omega) r rfl
      rw [sanitizeTyp, sanitizeTyp, hl, hr]
    | .TOnlyMember l u =>
      have hl := ih _ (by rw [← hDepth]; simp only [stripDepth]; omega) l rfl
      have hu := ih _ (by rw [← hDepth]; simp only [stripDepth]; omega) u rfl
      rw [sanitizeTyp, sanitizeTyp, hl, hu]
    | .TFn input (.mk output) =>
      have inLt : stripDepth input (λ _ => .only) < depth := by
        rw [← hDepth]; change stripDepth input (λ _ => .only) < max (stripDepth input (λ _ => .only)) (stripDepth (output .only) (λ _ => .only)) + 1; omega
      have outLt : stripDepth (output .only) (λ _ => .only) < depth := by
        rw [← hDepth]; change stripDepth (output .only) (λ _ => .only) < max (stripDepth input (λ _ => .only)) (stripDepth (output .only) (λ _ => .only)) + 1; omega
      have hIn := ih _ inLt input rfl
      have hOut := ih _ outLt (output .only) rfl
      rw [sanitizeTyp, sanitizeTyp, hIn]
      dsimp only [Pre.Binder.apply, Pre.Binder.mk]
      rw [hOut]
    | .TOnlySelection (.val (.onlyTypeDef body)) =>
      have hb := ih _ (by rw [← hDepth]; simp only [stripDepth]; exact Nat.lt_succ_self _) body rfl
      rw [sanitizeTyp, sanitizeTyp, hb]
    | .TOnlySelection (.val (.lit _))
    | .TOnlySelection (.val (.fn _ _))
    | .TOnlySelection (.val (.fnPrimitive _ _)) => rw [sanitizeTyp, sanitizeTyp]
    | .TOnlySelection (.ref carrier under) =>
      rw [sanitizeTyp, sanitizeTyp]
      have eqCond :
          (under.sourceIndex.down ≤ boundAbove ∧
            ∃ entry, captures under.sourceIndex.down = some entry ∧ ¬ isExactMember entry) ↔
          (under.sourceIndex.down ≤ boundAbove + 1 ∧
            ∃ entry, (captures.set (boundAbove + 1) (CompilerTyp.memberAlias slot)) under.sourceIndex.down = some entry ∧
              ¬ isExactMember entry) := by
        by_cases eqTop : boundAbove + 1 = under.sourceIndex.down
        · constructor
          · rintro ⟨le, _⟩; omega
          · rintro ⟨_, entry, found, bad⟩
            rw [NatBindings.get, ite_eq_left eqTop] at found
            cases Option.some.inj found
            exact absurd ⟨slot, _, .empty, rfl, .empty⟩ bad
        · constructor
          · rintro ⟨le, entry, found, bad⟩
            exact ⟨Nat.le_succ_of_le le, entry, by rw [NatBindings.get, ite_eq_right eqTop]; exact found, bad⟩
          · rintro ⟨le, entry, found, bad⟩
            rw [NatBindings.get, ite_eq_right eqTop] at found
            exact ⟨by omega, entry, found, bad⟩
      cases Classical.propDecidable
          (under.sourceIndex.down ≤ boundAbove ∧ ∃ entry, captures under.sourceIndex.down = some entry ∧ ¬ isExactMember entry) with
      | isTrue h =>
        cases Classical.propDecidable
            (under.sourceIndex.down ≤ boundAbove + 1 ∧
              ∃ entry, (captures.set (boundAbove + 1) (CompilerTyp.memberAlias slot)) under.sourceIndex.down = some entry ∧
                ¬ isExactMember entry) with
        | isTrue _ => rfl
        | isFalse h' => exact absurd (eqCond.mp h) h'
      | isFalse h =>
        cases Classical.propDecidable
            (under.sourceIndex.down ≤ boundAbove + 1 ∧
              ∃ entry, (captures.set (boundAbove + 1) (CompilerTyp.memberAlias slot)) under.sourceIndex.down = some entry ∧
                ¬ isExactMember entry) with
        | isTrue h' => exact absurd (eqCond.mpr h') h
        | isFalse _ => rfl

/-- Sanitize a `CompilerTyp`, preserving exact captures and making all captures exact. -/
private noncomputable def sanitizeCompilerTyp (compiled : CompilerTyp) : CompilerTyp :=
  ⟨compiled.n, sanitizeTyp compiled.captured compiled.n compiled.value, sanitizeCap compiled.captured⟩

/-- Sanitize and fill slot `key` throughout a semantic type. -/
private noncomputable def sanitizeFill (key : Nat) (argument : ExeVal) (ty : SemTyp) : SemTyp :=
  match ty with
  | .closure runtime compiled => .closure (fillRt key argument runtime) (sanitizeCompilerTyp compiled)
  | .meet left right => .meet (sanitizeFill key argument left) (sanitizeFill key argument right)
  | .join left right => .join (sanitizeFill key argument left) (sanitizeFill key argument right)

/-- Every `sanitizeFill` result has exact captures in all closures. -/
private theorem sanitizeFillExact (key : Nat) (argument : ExeVal) (ty : SemTyp) :
    semExact (sanitizeFill key argument ty) := by
  induction ty with
  | closure _ compiled => exact sanitizeCapExact compiled.captured
  | meet _ _ lIH rIH => exact ⟨lIH, rIH⟩
  | join _ _ lIH rIH => exact ⟨lIH, rIH⟩

/-- Sanitize a pure owner against `captures` and `boundAbove`, replacing references under non-exact captures. -/
private noncomputable def sanitizePureVal (captures : NatBindings CompilerTyp) (boundAbove : Nat)
    {level} (owner : Pure level) : Pure level :=
  match owner with
  | .val (.onlyTypeDef body) => .val (.onlyTypeDef (sanitizeTyp captures boundAbove body))
  | .val v => .val v
  | .ref carrier under =>
    match Classical.propDecidable
        (under.sourceIndex.down ≤ boundAbove ∧
          ∃ entry, captures under.sourceIndex.down = some entry ∧ ¬ isExactMember entry) with
    | .isTrue _ => .val (.lit "")
    | .isFalse _ => .ref carrier under

/-- Sanitize and fill a `PureClosure`. -/
private noncomputable def sanitizeFillPure (key : Nat) (argument : ExeVal) (pure : PureClosure) : PureClosure :=
  ⟨fillRt key argument pure.runtime, pure.n, sanitizePureVal pure.captured pure.n pure.value, sanitizeCap pure.captured⟩

/-- Substituting a hypothetical slot `key` into a `HasType` derivation (with `key ≤ n`) and transporting
to any pointwise-equal runtime preserves typing. -/
private theorem substHasType {key argument argBase}
    (argTyped : HasType argument.captured .empty argument.value.asTrm argBase)
    (argClosed : semScoped .empty argBase)
    {runtime targetRt context targetCtx} {term : Trm n} {ty}
    (typed : HasType runtime context term ty)
    (sameRt : ∀ (index : Nat), fillRt key argument runtime index = targetRt index)
    (ctxMatch : ∀ (index : Nat),
      if index = key then
        targetCtx key = none ∧
        ∀ (entry : SemTyp) (_found : context key = some entry),
          Sub targetCtx argBase (sanitizeFill key argument entry)
      else
        match context index with
        | none => targetCtx index = none
        | some entry => ∃ entry', targetCtx index = some entry' ∧
            Sub targetCtx entry' (sanitizeFill key argument entry))
    (keyLe : key ≤ n)
    (bounded : ∀ (index : Nat) (_present : targetCtx index ≠ none), index ≤ n) :
    HasType targetRt targetCtx term (sanitizeFill key argument ty) := by
  have sanitizeExactId : ∀ {c : CompilerTyp}, exactCaptures c → sanitizeCompilerTyp c = c := by
    intro c ex
    cases c with
    | mk lvl v cap =>
      dsimp only [sanitizeCompilerTyp]
      rw [sanitizeCapExactId ex, sanitizeTypExactId ex]
  have closedFill : ∀ {s : SemTyp} (_cl : semScoped .empty s) (ctx : NatBindings SemTyp),
      Sub ctx s (sanitizeFill key argument s) := by
    intro s
    induction s with
    | closure rt compiled =>
      intro cl ctx
      rw [sanitizeFill, sanitizeExactId (capScopedExact cl.1)]
      exact subClosedRt cl (λ idx v f => by
        rw [fillRtGet, fillRuntimeGet]
        by_cases h : idx = key
        · rw [ite_eq_left h, f]; rfl
        · rw [ite_eq_right h]; exact f) true
    | meet _ _ lIH rIH =>
      intro cl ctx
      exact .sub_and2 (.sub_and11 (lIH cl.1 ctx)) (.sub_and12 (rIH cl.2 ctx))
    | join _ _ lIH rIH =>
      intro cl ctx
      exact .sub_or1 (.sub_or21 (lIH cl.1 ctx)) (.sub_or22 (rIH cl.2 ctx))
  have stepMatch : ∀ {c₁ c₂ : NatBindings SemTyp}
      (_m : ∀ (index : Nat),
        if index = key then
          c₂ key = none ∧
          ∀ (entry : SemTyp) (_found : c₁ key = some entry),
            Sub c₂ argBase (sanitizeFill key argument entry)
        else
          match c₁ index with
          | none => c₂ index = none
          | some entry => ∃ entry', c₂ index = some entry' ∧ Sub c₂ entry' (sanitizeFill key argument entry))
      (fresh : Nat) (left right : SemTyp) (_neKey : fresh ≠ key) (_absent : c₂ fresh = none)
      (_rel : Sub (c₂.set fresh right) right (sanitizeFill key argument left)),
      ∀ (index : Nat),
        if index = key then
          (c₂.set fresh right) key = none ∧
          ∀ (entry : SemTyp) (_found : (c₁.set fresh left) key = some entry),
            Sub (c₂.set fresh right) argBase (sanitizeFill key argument entry)
        else
          match (c₁.set fresh left) index with
          | none => (c₂.set fresh right) index = none
          | some entry => ∃ entry', (c₂.set fresh right) index = some entry' ∧
              Sub (c₂.set fresh right) entry' (sanitizeFill key argument entry) := by
    intro c₁ c₂ m fresh left right neKey absent rel index
    by_cases eqKey : index = key
    · subst index
      simp only [↓reduceIte, NatBindings.get, ite_eq_right neKey]
      have mk := m key; simp only [↓reduceIte] at mk
      exact ⟨mk.1, λ e f => subWeaken (mk.2 e f) (λ i e' f' => natBindingsSetWeaken absent f')⟩
    · simp only [eqKey, ↓reduceIte]
      by_cases eqF : fresh = index
      · subst index
        simp only [NatBindings.get, ↓reduceIte]
        exact ⟨right, rfl, rel⟩
      · simp only [NatBindings.get, ite_eq_right eqF]
        have mi := m index; simp only [eqKey, ↓reduceIte] at mi
        cases hC1 : c₁ index with
        | none => rw [hC1] at mi; exact mi
        | some e =>
          rw [hC1] at mi
          obtain ⟨e', f', s'⟩ := mi
          exact ⟨e', f', subWeaken s' (λ i e'' f'' => natBindingsSetWeaken absent f'')⟩
  let sfFn (fn : FunctionType) : FunctionType :=
    ⟨fillRt key argument fn.runtime, sanitizeCompilerTyp fn.input,
      .mk (λ _ => sanitizeTyp fn.input.captured fn.input.n (fn.output.apply .only))⟩
  have sfFnAs : ∀ (fn : FunctionType), sanitizeFill key argument fn.asType = (sfFn fn).asType := by
    intro ⟨fRt, ⟨lvl, v, cap⟩, out⟩
    dsimp only [FunctionType.asType, sanitizeFill, sanitizeCompilerTyp, sfFn]
    rw [sanitizeTyp]
  have sfFnIn : ∀ (fn : FunctionType), sanitizeFill key argument fn.inputType = (sfFn fn).inputType := λ _ => rfl
  have sfFnOpen : ∀ (fn : FunctionType) (slot : Nat) (rt : ExeBindings),
      sanitizeFill key argument (fn.openOutput slot rt) = (sfFn fn).openOutput slot (fillRt key argument rt) := by
    intro ⟨fRt, ⟨lvl, v, cap⟩, out⟩ slot rt
    dsimp only [FunctionType.openOutput, sanitizeFill, sanitizeCompilerTyp, sfFn, CompilerTyp.instantiate]
    have hExAl : isExactMember (CompilerTyp.memberAlias slot) := ⟨slot, _, .empty, rfl, .empty⟩
    have hApp : (Pre.Binder.mk (P := SerialParams lvl) (λ _ => sanitizeTyp cap lvl (out.apply .only))).apply .only =
        sanitizeTyp cap lvl (out.apply .only) := rfl
    rw [hApp]
    simp only [sanitizeCap, ite_eq_left hExAl, ← sanitizeTypOpen cap lvl slot (out.apply .only)]
  let sfMem (mem : MemberType) : MemberType :=
    ⟨fillRt key argument mem.runtime, sanitizeCompilerTyp mem.lower,
      sanitizeTyp mem.lower.captured mem.lower.n mem.upper⟩
  have sfMemAs : ∀ (mem : MemberType), sanitizeFill key argument mem.asType = (sfMem mem).asType := by
    intro ⟨mRt, ⟨lvl, lo, cap⟩, hi⟩
    dsimp only [MemberType.asType, sanitizeFill, sanitizeCompilerTyp, sfMem]
    rw [sanitizeTyp]
  have sfSelection : ∀ (p : PureClosure),
      sanitizeFill key argument (selection p) = selection (sanitizeFillPure key argument p) := by
    intro ⟨rt, lvl, v, cap⟩
    cases v with
    | val w =>
      cases w <;> (dsimp only [selection, sanitizeFill, sanitizeCompilerTyp, sanitizeFillPure, sanitizePureVal]; rw [sanitizeTyp])
    | ref car u =>
      dsimp only [selection, sanitizeFill, sanitizeCompilerTyp, sanitizeFillPure, sanitizePureVal]
      rw [sanitizeTyp]
      cases Classical.propDecidable
          (u.sourceIndex.down ≤ lvl ∧ ∃ entry, cap u.sourceIndex.down = some entry ∧ ¬ isExactMember entry) <;> rfl
  have sanitizePureRefUnbad : ∀ {lvl : Nat} {cap : NatBindings CompilerTyp} {src : Parameters} {car : src.TRef}
      {u : src.Under (SerialParams lvl)}
      (_noBad : ¬ (u.sourceIndex.down ≤ lvl ∧ ∃ e, cap u.sourceIndex.down = some e ∧ ¬ isExactMember e)),
      sanitizePureVal cap lvl (.ref car u) = .ref car u := by
    intro lvl cap src car u noBad
    dsimp only [sanitizePureVal]
    cases Classical.propDecidable
        (u.sourceIndex.down ≤ lvl ∧ ∃ entry, cap u.sourceIndex.down = some entry ∧ ¬ isExactMember entry) with
    | isTrue h => exact absurd h noBad
    | isFalse _ => rfl
  have activeFill : ∀ {r₁ r₂ : ExeBindings} {c₁ c₂ : NatBindings SemTyp}
      (_sr : ∀ (i : Nat), fillRt key argument r₁ i = r₂ i)
      (_cm : ∀ (index : Nat),
        if index = key then
          c₂ key = none ∧
          ∀ (entry : SemTyp) (_found : c₁ key = some entry),
            Sub c₂ argBase (sanitizeFill key argument entry)
        else
          match c₁ index with
          | none => c₂ index = none
          | some entry => ∃ entry', c₂ index = some entry' ∧ Sub c₂ entry' (sanitizeFill key argument entry))
      (i : Nat), closureActive r₁ c₁ .empty i → closureActive r₂ c₂ .empty i := by
    intro r₁ r₂ c₁ c₂ sr cm i act
    simp only [closureActive, NatBindings.get] at act ⊢
    by_cases eqK : i = key
    · subst i
      left
      rw [← sr key, fillRtGet, fillRuntimeGet, ite_eq_left rfl]
      cases r₁ key <;> simp
    · rcases act with hr | hc
      · left
        rw [← sr i, fillRtGet, fillRuntimeGet, ite_eq_right eqK]
        exact hr
      · right
        have mi := cm i; simp only [eqK, ↓reduceIte] at mi
        cases hC1 : c₁ i with
        | none => exact absurd hC1 hc
        | some e =>
          rw [hC1] at mi
          obtain ⟨e', f', _⟩ := mi
          rw [f']; intro h; cases h
  revert sameRt ctxMatch keyLe bounded
  apply HasType.rec
    (motive_1 := λ c l r _ => ∀ {c₂}
      (_m : ∀ (index : Nat),
        if index = key then
          c₂ key = none ∧
          ∀ (entry : SemTyp) (_found : c key = some entry),
            Sub c₂ argBase (sanitizeFill key argument entry)
        else
          match c index with
          | none => c₂ index = none
          | some entry => ∃ entry', c₂ index = some entry' ∧ Sub c₂ entry' (sanitizeFill key argument entry)),
      Sub c₂ (sanitizeFill key argument l) (sanitizeFill key argument r))
    (motive_2 := λ c li ri l r _ => ∀ {c₂}
      (_m : ∀ (index : Nat),
        if index = key then
          c₂ key = none ∧
          ∀ (entry : SemTyp) (_found : c key = some entry),
            Sub c₂ argBase (sanitizeFill key argument entry)
        else
          match c index with
          | none => c₂ index = none
          | some entry => ∃ entry', c₂ index = some entry' ∧ Sub c₂ entry' (sanitizeFill key argument entry)),
      SameBinding c₂ li ri (fillRt key argument l) (fillRt key argument r))
    (motive_3 := λ c p t _ => ∀ {c₂}
      (_m : ∀ (index : Nat),
        if index = key then
          c₂ key = none ∧
          ∀ (entry : SemTyp) (_found : c key = some entry),
            Sub c₂ argBase (sanitizeFill key argument entry)
        else
          match c index with
          | none => c₂ index = none
          | some entry => ∃ entry', c₂ index = some entry' ∧ Sub c₂ entry' (sanitizeFill key argument entry)),
      Has c₂ (sanitizeFillPure key argument p) (sanitizeFill key argument t))
    (motive_4 := λ r c {lvl} a aT cal res _ => ∀ {r₂ c₂ aT'}
      (_sr : ∀ (i : Nat), fillRt key argument r i = r₂ i)
      (_m : ∀ (index : Nat),
        if index = key then
          c₂ key = none ∧
          ∀ (entry : SemTyp) (_found : c key = some entry),
            Sub c₂ argBase (sanitizeFill key argument entry)
        else
          match c index with
          | none => c₂ index = none
          | some entry => ∃ entry', c₂ index = some entry' ∧ Sub c₂ entry' (sanitizeFill key argument entry))
      (_argSub : Sub c₂ aT' (sanitizeFill key argument aT))
      (_argRt : ∀ {src : Parameters} {car} {u : src.Under (SerialParams lvl)} {v : ExeVal}
        (_isRef : a = .pure (.ref car u)) (_f : r₂ u.sourceIndex.down = some v),
        HasType v.captured .empty v.value.asTrm aT' ∧ semScoped .empty aT'),
      ∃ res', Calls r₂ c₂ a aT' (sanitizeFill key argument cal) res' ∧
        Sub c₂ res' (sanitizeFill key argument res))
    (motive_5 := λ r c {lvl} t ty _ => ∀ {r₂ c₂}
      (_sr : ∀ (i : Nat), fillRt key argument r i = r₂ i)
      (_m : ∀ (index : Nat),
        if index = key then
          c₂ key = none ∧
          ∀ (entry : SemTyp) (_found : c key = some entry),
            Sub c₂ argBase (sanitizeFill key argument entry)
        else
          match c index with
          | none => c₂ index = none
          | some entry => ∃ entry', c₂ index = some entry' ∧ Sub c₂ entry' (sanitizeFill key argument entry))
      (_kLe : key ≤ lvl)
      (_bnd : ∀ (i : Nat), c₂ i ≠ none → i ≤ lvl),
      HasType r₂ c₂ t (sanitizeFill key argument ty))
    (t := typed)
  -- Sub cases (23)
  case sub_bot => intro _ _ _ _ _ _ _; dsimp only [sanitizeFill, sanitizeCompilerTyp]; rw [sanitizeTyp]; exact .sub_bot _
  case sub_top => intro _ _ _ _ _ _ _; dsimp only [sanitizeFill, sanitizeCompilerTyp]; rw [sanitizeTyp]; exact .sub_top _
  case sub_lit => intro _ _ _ _ _ _ _ _ _; dsimp only [sanitizeFill, sanitizeCompilerTyp]; rw [sanitizeTyp, sanitizeTyp]; exact .sub_lit
  case sub_and11 => intro _ _ _ _ _ ih _ m; exact .sub_and11 (ih m)
  case sub_and12 => intro _ _ _ _ _ ih _ m; exact .sub_and12 (ih m)
  case sub_and2 => intro _ _ _ _ _ _ ih₁ ih₂ _ m; exact .sub_and2 (ih₁ m) (ih₂ m)
  case sub_or21 => intro _ _ _ _ _ ih _ m; exact .sub_or21 (ih m)
  case sub_or22 => intro _ _ _ _ _ ih _ m; exact .sub_or22 (ih m)
  case sub_or1 => intro _ _ _ _ _ _ ih₁ ih₂ _ m; exact .sub_or1 (ih₁ m) (ih₂ m)
  case sub_and_open => intro _ _ _ _ _ _ _ _; dsimp only [sanitizeFill, sanitizeCompilerTyp]; rw [sanitizeTyp]; exact .sub_and_open
  case sub_and_close => intro _ _ _ _ _ _ _ _; dsimp only [sanitizeFill, sanitizeCompilerTyp]; rw [sanitizeTyp]; exact .sub_and_close
  case sub_or_open => intro _ _ _ _ _ _ _ _; dsimp only [sanitizeFill, sanitizeCompilerTyp]; rw [sanitizeTyp]; exact .sub_or_open
  case sub_or_close => intro _ _ _ _ _ _ _ _; dsimp only [sanitizeFill, sanitizeCompilerTyp]; rw [sanitizeTyp]; exact .sub_or_close
  case sub_or_elim => intro _ _ _ _ _ _; exact .sub_or_elim _ _ _
  case sub_refl_sel =>
    intro _ rt₁ rt₂ n₁ n₂ i₁ i₂ cap₁ cap₂ _ _ car₁ car₂ u₁ u₂ ls rs lo ro _ ih c₂ m
    rw [sfSelection, sfSelection]
    have h1 : ¬ (u₁.sourceIndex.down ≤ n₁ ∧ ∃ e, cap₁ u₁.sourceIndex.down = some e ∧ ¬ isExactMember e) := by
      rintro ⟨_, e, f, _⟩; rw [ls, lo] at f; cases f
    have h2 : ¬ (u₂.sourceIndex.down ≤ n₂ ∧ ∃ e, cap₂ u₂.sourceIndex.down = some e ∧ ¬ isExactMember e) := by
      rintro ⟨_, e, f, _⟩; rw [rs, ro] at f; cases f
    dsimp only [sanitizeFillPure]
    rw [sanitizePureRefUnbad h1, sanitizePureRefUnbad h2]
    exact .sub_refl_sel ls rs (by rw [sanitizeCapGet, lo]) (by rw [sanitizeCapGet, ro]) (ih m)
  case sub_refl_sel_val =>
    intro _ rt₁ rt₂ n₁ n₂ cap₁ cap₂ l r lnm rnm _ _
    rw [sfSelection, sfSelection]
    cases l with
    | onlyTypeDef b => exact absurd rfl (lnm b)
    | lit _
    | fn _ _
    | fnPrimitive _ _ =>
      cases r with
      | onlyTypeDef b => exact absurd rfl (rnm b)
      | lit _
      | fn _ _
      | fnPrimitive _ _ =>
        exact .sub_refl_sel_val (λ _ h => by cases h) (λ _ h => by cases h)
  case sub_sel1 =>
    intro _ p mem _ ih _ m
    rw [sfSelection]
    have hHas := ih m; rw [sfMemAs] at hHas
    exact .sub_sel1 (member := sfMem mem) hHas
  case sub_sel2 =>
    intro _ p mem _ ih _ m
    rw [sfSelection]
    have hHas := ih m; rw [sfMemAs] at hHas
    exact .sub_sel2 (member := sfMem mem) hHas
  case sub_mem =>
    intro _ l r _ _ ihL ihU _ m
    rw [sfMemAs, sfMemAs]
    exact .sub_mem (left := sfMem l) (right := sfMem r) (ihL m) (ihU m)
  case sub_mem_meet =>
    intro _ l r f s t _ _ _ _ ih₁ ih₂ ihL ihU _ m
    rw [sfMemAs]
    have h₁ := ih₁ m; rw [sfMemAs] at h₁
    have h₂ := ih₂ m; rw [sfMemAs] at h₂
    exact .sub_mem_meet (first := sfMem f) (second := sfMem s) (target := sfMem t) h₁ h₂ (ihL m) (ihU m)
  case sub_all =>
    intro _ l r excluded _ _ ihIn ihOut c₂ m
    rw [sfFnAs, sfFnAs]
    refine .sub_all (key :: (excluded ++ bindingKeys c₂ ++ bindingKeys l.runtime ++ bindingKeys r.runtime)) (ihIn m)
      (λ fresh avail _ _ => ?_)
    simp only [List.mem_cons, List.mem_append, not_or] at avail
    obtain ⟨neKey, ⟨⟨⟨notEx, notC2⟩, notL⟩, notR⟩⟩ := avail
    have hOut := ihOut fresh notEx (bindingKeysNone notL) (bindingKeysNone notR)
      (stepMatch m fresh r.inputType (sfFn r).inputType neKey (bindingKeysNone notC2)
        (subReflExact (sanitizeFillExact key argument r.inputType)))
    rw [sfFnOpen l fresh l.runtime, sfFnOpen r fresh r.runtime] at hOut
    exact hOut
  case sub_fn_meet =>
    intro _ l r t excluded _ _ _ ihL ihR ihOut c₂ m
    simp only [sanitizeFill, sfFnAs]
    refine .sub_fn_meet (key :: (excluded ++ bindingKeys c₂ ++ bindingKeys l.runtime ++
      bindingKeys r.runtime ++ bindingKeys t.runtime)) (ihL m) (ihR m) (λ fresh avail _ _ _ => ?_)
    simp only [List.mem_cons, List.mem_append, not_or] at avail
    obtain ⟨neKey, ⟨⟨⟨⟨notEx, notC2⟩, notL⟩, notR⟩, notT⟩⟩ := avail
    have hOut := ihOut fresh notEx (bindingKeysNone notL) (bindingKeysNone notR) (bindingKeysNone notT)
      (stepMatch m fresh t.inputType (sfFn t).inputType neKey (bindingKeysNone notC2)
        (subReflExact (sanitizeFillExact key argument t.inputType)))
    simp only [sanitizeFill, sfFnOpen l fresh l.runtime, sfFnOpen r fresh r.runtime, sfFnOpen t fresh t.runtime] at hOut
    exact hOut
  case sub_trans => intro _ _ _ _ _ _ ih₁ ih₂ _ m; exact .sub_trans (ih₁ m) (ih₂ m)
  -- SameBinding cases (3)
  case hypothetical =>
    intro _ idx l r entry lu ru b c₂ m
    by_cases eqK : idx = key
    · subst idx
      exact .runtime (value := argument)
        (by rw [fillRtGet, fillRuntimeGet, ite_eq_left rfl, lu]; rfl)
        (by rw [fillRtGet, fillRuntimeGet, ite_eq_left rfl, ru]; rfl)
    · have mi := m idx; simp only [eqK, ↓reduceIte, b] at mi
      obtain ⟨e', f', _⟩ := mi
      exact .hypothetical (by rw [fillRtGet, fillRuntimeGet, ite_eq_right eqK]; exact lu)
        (by rw [fillRtGet, fillRuntimeGet, ite_eq_right eqK]; exact ru) f'
  case runtime =>
    intro _ li ri l r val lf rf _ _
    have lift : ∀ {rt : ExeBindings} {i : Nat}, rt i = some val → fillRt key argument rt i = some val := by
      intro rt i f
      rw [fillRtGet, fillRuntimeGet]
      by_cases h : i = key
      · rw [ite_eq_left h, f]; rfl
      · rw [ite_eq_right h]; exact f
    exact .runtime (lift lf) (lift rf)
  case unbound =>
    intro _ idx l r lu ru nc c₂ m
    by_cases eqK : idx = key
    · subst idx
      exact .runtime (value := argument)
        (by rw [fillRtGet, fillRuntimeGet, ite_eq_left rfl, lu]; rfl)
        (by rw [fillRtGet, fillRuntimeGet, ite_eq_left rfl, ru]; rfl)
    · have mi := m idx; simp only [eqK, ↓reduceIte, nc] at mi
      exact .unbound (by rw [fillRtGet, fillRuntimeGet, ite_eq_right eqK]; exact lu)
        (by rw [fillRtGet, fillRuntimeGet, ite_eq_right eqK]; exact ru) mi
  -- Has cases (5)
  case has_mem => intro _ _ _ _ body _ _; dsimp only [sanitizeFillPure, sanitizePureVal, sanitizeFill, sanitizeCompilerTyp]; rw [sanitizeTyp]; exact .has_mem _
  case has_var =>
    intro _ rt lvl cap idx entry _ car u s unsh nr found c₂ m
    have noBad : ¬ (u.sourceIndex.down ≤ lvl ∧ ∃ e, cap u.sourceIndex.down = some e ∧ ¬ isExactMember e) := by
      rintro ⟨_, e, f, _⟩; rw [s, unsh] at f; cases f
    dsimp only [sanitizeFillPure]
    rw [sanitizePureRefUnbad noBad]
    by_cases eqK : idx = key
    · rw [eqK] at s unsh nr found
      have mk := m key; simp only [↓reduceIte] at mk
      have hRtF : fillRt key argument rt key = some argument := by
        rw [fillRtGet, fillRuntimeGet, ite_eq_left rfl, nr]; rfl
      exact .has_sub (.has_runtime s (by rw [sanitizeCapGet, unsh]) hRtF argTyped argClosed) (mk.2 entry found)
    · have mi := m idx; simp only [eqK, ↓reduceIte, found] at mi
      obtain ⟨e', f', s'⟩ := mi
      exact .has_sub (.has_var s (by rw [sanitizeCapGet, unsh])
        (by rw [fillRtGet, fillRuntimeGet, ite_eq_right eqK]; exact nr) f') s'
  case has_cap =>
    intro _ rt lvl m cap cap' idx _ car u body s ex' found c₂ _
    have hIsEx : isExactMember ⟨m, .TOnlyMember body body, cap'⟩ := ⟨m, body, cap', rfl, ex'⟩
    have noBad : ¬ (u.sourceIndex.down ≤ lvl ∧ ∃ e, cap u.sourceIndex.down = some e ∧ ¬ isExactMember e) := by
      rintro ⟨_, e, f, bad⟩
      rw [s, found] at f
      cases Option.some.inj f
      exact bad hIsEx
    dsimp only [sanitizeFillPure, sanitizeFill]
    rw [sanitizePureRefUnbad noBad, sanitizeExactId (c := ⟨m, .TOnlyMember body body, cap'⟩) ex']
    exact .has_cap s ex' (by rw [sanitizeCapGet, found]; dsimp only; rw [ite_eq_left hIsEx])
  case has_runtime =>
    intro _ rt lvl cap idx val ty _ car u s unsh found valT cl _ c₂ _
    have noBad : ¬ (u.sourceIndex.down ≤ lvl ∧ ∃ e, cap u.sourceIndex.down = some e ∧ ¬ isExactMember e) := by
      rintro ⟨_, e, f, _⟩; rw [s, unsh] at f; cases f
    dsimp only [sanitizeFillPure]
    rw [sanitizePureRefUnbad noBad]
    have hRtF : fillRt key argument rt idx = some val := by
      rw [fillRtGet, fillRuntimeGet]
      by_cases h : idx = key
      · rw [ite_eq_left h, found]; rfl
      · rw [ite_eq_right h]; exact found
    exact .has_sub (.has_runtime s (by rw [sanitizeCapGet, unsh]) hRtF valT cl) (closedFill cl c₂)
  case has_sub => intro _ _ _ _ _ _ ihH ihS _ m; exact .has_sub (ihH m) (ihS m)
  -- Calls cases (7)
  case arrow_ref =>
    intro r c lvl aT entry _ car u cal acc noRt calNoRt found ihAcc r₂ c₂ aT' sr m argSub argRt
    rw [sfFnAs]
    have acc' : Sub c₂ aT' (sfFn cal).inputType := .sub_trans argSub (ihAcc m)
    by_cases eqK : u.sourceIndex.down = key
    · have noRtK : r key = none := by rwa [← eqK]
      have calNoRtK : cal.runtime key = none := by rwa [← eqK]
      have hRtF : r₂ u.sourceIndex.down = some argument := by
        rw [← sr _, eqK, fillRtGet, fillRuntimeGet, ite_eq_left rfl, noRtK]; rfl
      obtain ⟨hArgT, hArgCl⟩ := argRt rfl hRtF
      have hCalF : (sfFn cal).runtime key = some argument := by
        dsimp only [sfFn]
        rw [fillRtGet, fillRuntimeGet, ite_eq_left rfl, calNoRtK]; rfl
      refine ⟨(sfFn cal).openOutput key ((sfFn cal).runtime.set key argument),
        .arrow_runtime key acc' hRtF hArgT hArgCl (.inl hCalF), ?_⟩
      rw [eqK, sfFnOpen cal key cal.runtime]
      refine subExactRtExt (compiled := CompilerTyp.instantiate
          ⟨(sfFn cal).input.n + 1, (sfFn cal).output.apply .only, (sfFn cal).input.captured⟩
          (CompilerTyp.memberAlias key))
        (.set (sanitizeCapExact cal.input.captured) .empty) (λ idx => ?_) true
      by_cases eqI : key = idx
      · subst idx; rw [NatBindings.get, ite_eq_left rfl]; exact hCalF.symm
      · rw [NatBindings.get, ite_eq_right eqI]
    · have mi := m u.sourceIndex.down; simp only [eqK, ↓reduceIte, found] at mi
      obtain ⟨e', f', _⟩ := mi
      have hRtNone : r₂ u.sourceIndex.down = none := by
        rw [← sr _, fillRtGet, fillRuntimeGet, ite_eq_right eqK]; exact noRt
      have hCalNone : (sfFn cal).runtime u.sourceIndex.down = none := by
        dsimp only [sfFn]
        rw [fillRtGet, fillRuntimeGet, ite_eq_right eqK]; exact calNoRt
      refine ⟨(sfFn cal).openOutput u.sourceIndex.down, .arrow_ref acc' hRtNone hCalNone f', ?_⟩
      rw [sfFnOpen cal u.sourceIndex.down cal.runtime]
      exact subReflExact (by
        have h := sanitizeFillExact key argument (cal.openOutput u.sourceIndex.down)
        rwa [sfFnOpen cal u.sourceIndex.down cal.runtime] at h)
  case arrow_runtime =>
    intro r c lvl aT val _ car u cal slot acc found valT cl calFr ihAcc _ r₂ c₂ aT' sr m argSub argRt
    rw [sfFnAs]
    have acc' : Sub c₂ aT' (sfFn cal).inputType := .sub_trans argSub (ihAcc m)
    have hRtF : r₂ u.sourceIndex.down = some val := by
      rw [← sr _, fillRtGet, fillRuntimeGet]
      by_cases h : u.sourceIndex.down = key
      · rw [ite_eq_left h, found]; rfl
      · rw [ite_eq_right h]; exact found
    obtain ⟨hArgT, hArgCl⟩ := argRt rfl hRtF
    have hScopeLe : CompilerTyp.scopeIndex (sfFn cal).input ≤ CompilerTyp.scopeIndex cal.input := by
      rcases cal with ⟨cRt, ⟨lvl', v', cap'⟩, cOut⟩
      dsimp only [sfFn, sanitizeCompilerTyp]
      rw [CompilerTyp.scopeIndex, CompilerTyp.scopeIndex]
      exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (sanitizeCapBindingIndexLe cap') (Nat.le_max_right _ _)⟩
    by_cases eqSlot : slot = key
    · subst slot
      rcases calFr with hasVal | ⟨calNone, ltKey⟩
      · have hCalVal : (sfFn cal).runtime key = some val := by
          dsimp only [sfFn]; rw [fillRtGet, fillRuntimeGet, ite_eq_left rfl, hasVal]; rfl
        refine ⟨(sfFn cal).openOutput key ((sfFn cal).runtime.set key val),
          .arrow_runtime key acc' hRtF hArgT hArgCl (.inl hCalVal), ?_⟩
        rw [sfFnOpen cal key (cal.runtime.set key val)]
        refine subExactRtExt (compiled := CompilerTyp.instantiate
            ⟨(sfFn cal).input.n + 1, (sfFn cal).output.apply .only, (sfFn cal).input.captured⟩
            (CompilerTyp.memberAlias key))
          (.set (sanitizeCapExact cal.input.captured) .empty) (λ idx => ?_) true
        dsimp only [sfFn]
        rw [fillRtGet, fillRuntimeGet]
        by_cases eqI : key = idx
        · subst idx; simp [NatBindings.get]
        · simp [NatBindings.get, eqI, Ne.symm eqI, fillRtGet, fillRuntimeGet]
      · let freshSlot := max (max (CompilerTyp.scopeIndex cal.input + 1) key)
          ((bindingKeys (sfFn cal).runtime).foldl max 0) + 1
        have gtScope : CompilerTyp.scopeIndex (sfFn cal).input + 1 < freshSlot := by omega
        have gtKey : key < freshSlot := by omega
        have freshAbsent : (sfFn cal).runtime freshSlot = none := by
          refine bindingKeysNone (λ mem => ?_)
          have le := memLeFoldlMax (init := 0) mem
          omega
        refine ⟨(sfFn cal).openOutput freshSlot ((sfFn cal).runtime.set freshSlot val),
          .arrow_runtime freshSlot acc' hRtF hArgT hArgCl (.inr ⟨freshAbsent, gtScope⟩), ?_⟩
        rw [sfFnOpen cal key (cal.runtime.set key val)]
        have fillSetEq : fillRt key argument (cal.runtime.set key val) = cal.runtime.set key val := by
          dsimp only [fillRt]; rw [ite_eq_left rfl]
        rw [fillSetEq]
        dsimp only [FunctionType.openOutput, CompilerTyp.instantiate, sfFn, sanitizeCompilerTyp]
        refine subClosureByAgreement (sanitizeTyp cal.input.captured cal.input.n (cal.output.apply .only)) (λ idx inSc => ?_) true
        by_cases atB : cal.input.n + 1 = idx
        · subst idx
          exact .runtime (leftSlot := freshSlot) (rightSlot := key)
            (.inr (by simp [NatBindings.get])) (.inr (by simp [NatBindings.get]))
            (λ _ => .runtime (value := val) (by simp [NatBindings.get]) (by simp [NatBindings.get]))
        · have ltScope : idx ≤ CompilerTyp.scopeIndex cal.input := by
            have idxLe : idx ≤ cal.input.n := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne inSc (Ne.symm atB))
            rcases cal with ⟨cRt, ⟨lvl', v', cap'⟩, cOut⟩
            rw [CompilerTyp.scopeIndex]
            exact Nat.le_trans idxLe (Nat.le_max_left _ _)
          have agreeInner : ∀ {caps : NatBindings CompilerTyp} (_ex : ExactCapturesBindings caps)
              (_bnd : CompilerTyp.bindingIndex caps ≤ CompilerTyp.scopeIndex cal.input) (j : Nat)
              (_jLe : j ≤ CompilerTyp.scopeIndex cal.input),
              slotAgreement ((fillRt key argument cal.runtime).set freshSlot val) (cal.runtime.set key val) caps caps j := by
            intro caps ex
            induction ex with
            | empty =>
              intro _ j jLe
              have neF : freshSlot ≠ j := by omega
              have neK : key ≠ j := by omega
              exact .runtime (.inl ⟨rfl, rfl⟩) (.inl ⟨rfl, rfl⟩)
                (sameBindingAt (by rw [NatBindings.get, ite_eq_right neF, fillRtGet, fillRuntimeGet,
                  ite_eq_right (Ne.symm neK), NatBindings.get, ite_eq_right neK]))
            | @set prev eK depth inner body _ innerEx prevIH innerIH =>
              intro bnd j jLe
              rw [CompilerTyp.bindingIndex, CompilerTyp.scopeIndex] at bnd
              have bndDepth : depth ≤ CompilerTyp.scopeIndex cal.input := by omega
              have bndInner : CompilerTyp.bindingIndex inner ≤ CompilerTyp.scopeIndex cal.input := by omega
              have bndPrev : CompilerTyp.bindingIndex prev ≤ CompilerTyp.scopeIndex cal.input := by omega
              by_cases same : eK = j
              · subst j
                exact .member (by simp [NatBindings.get]) (by simp [NatBindings.get]) innerEx innerEx
                  (λ _ up => subClosureByAgreement body (λ i iLe => innerIH bndInner i (Nat.le_trans iLe bndDepth)) up)
              · exact slotAgreementSetNe same (prevIH bndPrev j jLe)
          have bndSan : CompilerTyp.bindingIndex (sanitizeCap cal.input.captured) ≤ CompilerTyp.scopeIndex cal.input := by
            cases cal.input with
            | mk lvl' v' cap' =>
              rw [CompilerTyp.scopeIndex]
              exact Nat.le_trans (sanitizeCapBindingIndexLe cap') (Nat.le_max_right _ _)
          exact slotAgreementSetNe atB (agreeInner (sanitizeCapExact cal.input.captured) bndSan idx ltScope)
    · have hCalFr' : (sfFn cal).runtime slot = some val ∨
          ((sfFn cal).runtime slot = none ∧ CompilerTyp.scopeIndex (sfFn cal).input + 1 < slot) := by
        dsimp only [sfFn]
        rw [fillRtGet, fillRuntimeGet, ite_eq_right eqSlot]
        exact calFr.imp_right (λ ⟨hN, hLt⟩ => ⟨hN, Nat.lt_of_le_of_lt (Nat.succ_le_succ hScopeLe) hLt⟩)
      refine ⟨(sfFn cal).openOutput slot ((sfFn cal).runtime.set slot val),
        .arrow_runtime slot acc' hRtF hArgT hArgCl hCalFr', ?_⟩
      rw [sfFnOpen cal slot (cal.runtime.set slot val)]
      have hComm : fillRt key argument (cal.runtime.set slot val) = (fillRt key argument cal.runtime).set slot val := by
        dsimp only [fillRt]; rw [ite_eq_right eqSlot]
      rw [hComm]
      exact subReflExact (by
        have h := sanitizeFillExact key argument (cal.openOutput slot (cal.runtime.set slot val))
        rwa [sfFnOpen cal slot (cal.runtime.set slot val), hComm] at h)
  case arrow =>
    intro r c lvl a aT cal res acc excluded out ihAcc ihOut r₂ c₂ aT' sr m argSub _
    rw [sfFnAs]
    have acc' : Sub c₂ aT' (sfFn cal).inputType := .sub_trans argSub (ihAcc m)
    refine ⟨sanitizeFill key argument res, .arrow acc'
      (key :: (excluded ++ bindingKeys c₂ ++ bindingKeys cal.runtime)) (λ fresh avail _ => ?_),
      subReflExact (sanitizeFillExact key argument res)⟩
    simp only [List.mem_cons, List.mem_append, not_or] at avail
    obtain ⟨neKey, ⟨⟨notEx, notC2⟩, notCal⟩⟩ := avail
    have hOut := ihOut fresh notEx (bindingKeysNone notCal)
      (stepMatch m fresh aT aT' neKey (bindingKeysNone notC2)
        (subWeaken argSub (λ i e f => natBindingsSetWeaken (bindingKeysNone notC2) f)))
    rw [sfFnOpen cal fresh cal.runtime] at hOut
    exact hOut
  case bottom =>
    intro r c lvl a aT calRt m cap r₂ c₂ aT' _ _ _ _
    dsimp only [sanitizeFill, sanitizeCompilerTyp]
    rw [sanitizeTyp]
    refine ⟨.closure r₂ (uncaptured (.TBot : Typ lvl)), .bottom, .sub_bot _⟩
  case narrow =>
    intro r c lvl a aT cal acc res sub _ ihSub ihCall r₂ c₂ aT' sr m argSub argRt
    obtain ⟨res', hCall, hSub⟩ := ihCall sr m argSub argRt
    exact ⟨res', .narrow (ihSub m) hCall, hSub⟩
  case meet =>
    intro r c lvl a aT cal f s _ _ ihL ihR r₂ c₂ aT' sr m argSub argRt
    obtain ⟨f', hL, sL⟩ := ihL sr m argSub argRt
    obtain ⟨s', hR, sR⟩ := ihR sr m argSub argRt
    exact ⟨.meet f' s', .meet hL hR, .sub_and2 (.sub_and11 sL) (.sub_and12 sR)⟩
  case join =>
    intro r c lvl a aT l r' f s _ _ ihL ihR r₂ c₂ aT' sr m argSub argRt
    obtain ⟨f', hL, sL⟩ := ihL sr m argSub argRt
    obtain ⟨s', hR, sR⟩ := ihR sr m argSub argRt
    exact ⟨.join f' s', .join hL hR, .sub_or1 (.sub_or21 sL) (.sub_or22 sR)⟩
  -- HasType cases (10)
  case typing_lit =>
    intro r c lvl repr r₂ c₂ _ _ _ _
    dsimp only [sanitizeFill, sanitizeCompilerTyp, uncaptured]
    rw [sanitizeTyp.eq_def]
    exact .typing_sub (.typing_lit repr) .sub_lit
  case typing_mem =>
    intro r c lvl body inSc r₂ c₂ sr m _ _
    have inSc' := typScopedMono (activeFill sr m) inSc
    rw [sanitizeFill, sanitizeExactId (c := uncaptured (.TOnlyMember body body)) .empty]
    exact .typing_sub (.typing_mem body inSc')
      (subExactRtExt (compiled := uncaptured (.TOnlyMember body body)) .empty (λ i => (sr i).symm) true)
  case typing_fn =>
    intro r c lvl input body output inSc outSc _ ih r₂ c₂ sr m kLe bnd
    have inSc' := typScopedMono (activeFill sr m) inSc
    have outSc' := typScopedMono (λ i h => h.imp_right (activeFill sr m i)) outSc
    have neTop : lvl + 1 ≠ key := by omega
    have absentTop : c₂ (lvl + 1) = none := by
      cases hC : c₂ (lvl + 1) with
      | none => rfl
      | some _ =>
        have le := bnd (lvl + 1) (by rw [hC]; intro h; cases h)
        omega
    have inSub : Sub (c₂.set (lvl + 1) (.closure r₂ (uncaptured input)))
        (.closure r₂ (uncaptured input))
        (sanitizeFill key argument (.closure r (uncaptured input))) := by
      rw [sanitizeFill, sanitizeExactId (c := uncaptured input) .empty]
      exact subExactRtExt (compiled := uncaptured input) .empty (λ i => (sr i).symm) true
    have srWithout : ∀ (i : Nat), fillRt key argument (r.without (lvl + 1)) i = (r₂.without (lvl + 1)) i := by
      intro i
      rw [fillRtWithoutNe neTop, natBindingsWithoutGet, natBindingsWithoutGet, sr i]
    have bodyT := ih srWithout (stepMatch m (lvl + 1) (.closure r (uncaptured input))
      (.closure r₂ (uncaptured input)) neTop absentTop inSub) (Nat.le_succ_of_le kLe) (λ i hi => by
      by_cases eqTop : lvl + 1 = i
      · exact eqTop ▸ Nat.le_refl _
      · rw [NatBindings.get, ite_eq_right eqTop] at hi
        exact Nat.le_succ_of_le (bnd i hi))
    rw [sanitizeFill, sanitizeExactId (c := uncaptured (output.apply .only)) .empty] at bodyT
    have outSub : Sub (c₂.set (lvl + 1) (.closure r₂ (uncaptured input)))
        (.closure (fillRt key argument (r.without (lvl + 1))) (uncaptured (output.apply .only)))
        (.closure (r₂.without (lvl + 1)) (uncaptured (output.apply .only))) :=
      subExactRtExt (compiled := uncaptured (output.apply .only)) .empty srWithout true
    rw [sanitizeFill, sanitizeExactId (c := uncaptured (.TFn input output)) .empty]
    have fnSub : Sub c₂ (.closure r₂ (uncaptured (.TFn input output)))
        (.closure (fillRt key argument r) (uncaptured (.TFn input output))) :=
      subExactRtExt (compiled := uncaptured (.TFn input output)) .empty (λ i => (sr i).symm) true
    exact .typing_sub (.typing_fn inSc' outSc' (.typing_sub bodyT outSub)) fnSub
  case typing_primitive =>
    intro r c lvl output op outSc r₂ c₂ sr m _ _
    have outSc' := typScopedMono (λ i h => h.imp_right (activeFill sr m i)) outSc
    rw [sanitizeFill, sanitizeExactId (c := uncaptured (.TFn .TLit output)) .empty]
    have fnSub : Sub c₂ (.closure r₂ (uncaptured (.TFn .TLit output)))
        (.closure (fillRt key argument r) (uncaptured (.TFn .TLit output))) :=
      subExactRtExt (compiled := uncaptured (.TFn .TLit output)) .empty (λ i => (sr i).symm) true
    exact .typing_sub (.typing_primitive output op outSc') fnSub
  case typing_var =>
    intro r c lvl ty _ car u noRt found r₂ c₂ sr m _ _
    by_cases eqK : u.sourceIndex.down = key
    · have noRtK : r key = none := by rwa [← eqK]
      have foundK : c key = some ty := by rwa [← eqK]
      have mk := m key; simp only [↓reduceIte] at mk
      have hRtF : r₂ u.sourceIndex.down = some argument := by
        rw [← sr _, eqK, fillRtGet, fillRuntimeGet, ite_eq_left rfl, noRtK]; rfl
      exact .typing_sub (.typing_runtime hRtF argTyped argClosed) (mk.2 ty foundK)
    · have mi := m u.sourceIndex.down; simp only [eqK, ↓reduceIte, found] at mi
      obtain ⟨e', f', s'⟩ := mi
      have hRtNone : r₂ u.sourceIndex.down = none := by
        rw [← sr _, fillRtGet, fillRuntimeGet, ite_eq_right eqK]; exact noRt
      exact .typing_sub (.typing_var hRtNone f') s'
  case typing_runtime =>
    intro r c lvl val ty _ car u found valT cl _ r₂ c₂ sr _ _ _
    have hRtF : r₂ u.sourceIndex.down = some val := by
      rw [← sr _, fillRtGet, fillRuntimeGet]
      by_cases h : u.sourceIndex.down = key
      · rw [ite_eq_left h, found]; rfl
      · rw [ite_eq_right h]; exact found
    exact .typing_sub (.typing_runtime hRtF valT cl) (closedFill cl c₂)
  case typing_app =>
    intro r c lvl fn arg cal aT res _ _ _ fnIH argIH callIH r₂ c₂ sr m kLe bnd
    have hFn := fnIH sr m kLe bnd
    have hArg := argIH sr m kLe bnd
    cases arg with
    | pure p =>
      cases p with
      | val v =>
        obtain ⟨res', hCall, hSub⟩ := callIH sr m (subReflExact (sanitizeFillExact key argument aT))
          (λ eq => by cases eq)
        exact .typing_sub (.typing_app hFn hArg hCall) hSub
      | ref car u =>
        cases hR2 : r₂ u.sourceIndex.down with
        | none =>
          obtain ⟨res', hCall, hSub⟩ := callIH sr m (subReflExact (sanitizeFillExact key argument aT))
            (λ eq f => by cases Pre.AST.pure.inj eq; rw [hR2] at f; cases f)
          exact .typing_sub (.typing_app hFn hArg hCall) hSub
        | some v =>
          obtain ⟨base, hBaseT, hBaseCl, hBaseSub⟩ := refBaseTyping hArg hR2
          obtain ⟨res', hCall, hSub⟩ := callIH sr m hBaseSub (λ eq f => by
            cases Pre.AST.pure.inj eq
            cases Option.some.inj (hR2.symm.trans f)
            exact ⟨hBaseT, hBaseCl⟩)
          exact .typing_sub (.typing_app hFn (.typing_runtime hR2 hBaseT hBaseCl) hCall) hSub
    | apply f a =>
      obtain ⟨res', hCall, hSub⟩ := callIH sr m (subReflExact (sanitizeFillExact key argument aT))
        (λ eq => by cases eq)
      exact .typing_sub (.typing_app hFn hArg hCall) hSub
  case typing_app_bot =>
    intro r c lvl fn arg cal _ _ fnIH argIH r₂ c₂ sr m kLe bnd
    have hFn := fnIH sr m kLe bnd
    have hArg := argIH sr m kLe bnd
    rw [sanitizeFill, sanitizeExactId (c := uncaptured (.TBot : Typ lvl)) .empty] at hArg ⊢
    exact .typing_sub (.typing_app_bot hFn (.typing_sub hArg (.sub_bot _))) (.sub_bot _)
  case typing_and =>
    intro r c lvl t f s _ _ ihL ihR r₂ c₂ sr m kLe bnd
    exact .typing_and (ihL sr m kLe bnd) (ihR sr m kLe bnd)
  case typing_sub =>
    intro r c lvl t l r' _ _ ihT ihS r₂ c₂ sr m kLe bnd
    exact .typing_sub (ihT sr m kLe bnd) (ihS m)

/-- Semantic typing contract satisfied by the runtime call outcome of `callee` applied to `argument`. -/
private def callResultTyped (argument callee : ExeVal) (typ : SemTyp) : Prop :=
  match prepareCall callee argument with
  | none => False
  | some (.beta body captured) =>
    ∃ base, HasType captured .empty body base ∧ Sub .empty base typ
  | some (.primitive validate) =>
    ∀ (result : Return ExeVal) {budget} (_validated : validate budget = .yield result),
      result.isSafe (λ resVal =>
        ∃ base, HasType resVal.captured .empty resVal.value.asTrm base ∧ Sub .empty base typ)

/-- Lift a base-subtyping implication through `callResultTyped`. -/
private theorem callResultMap {argument callee left right}
    (typed : callResultTyped argument callee left)
    (step : ∀ {base} (_sub : Sub .empty base left), Sub .empty base right) :
    callResultTyped argument callee right := by
  unfold callResultTyped at typed ⊢
  cases hPrep : prepareCall callee argument with
  | none => rw [hPrep] at typed; exact typed
  | some app =>
    rw [hPrep] at typed
    cases app with
    | beta body captured =>
      obtain ⟨base, hBase, hSub⟩ := typed
      exact ⟨base, hBase, step hSub⟩
    | primitive validate =>
      intro result budget validated
      cases result with
      | corrupted _ => trivial
      | some resVal =>
        obtain ⟨base, hBase, hSub⟩ := typed (.some resVal) validated
        exact ⟨base, hBase, step hSub⟩

/-- `callResultTyped` is closed under semantic intersections. -/
private theorem callResultMeet {argument callee left right}
    (leftTyped : callResultTyped argument callee left) (rightTyped : callResultTyped argument callee right) :
    callResultTyped argument callee (.meet left right) := by
  unfold callResultTyped at leftTyped rightTyped ⊢
  cases hPrep : prepareCall callee argument with
  | none => rw [hPrep] at leftTyped; exact leftTyped
  | some app =>
    rw [hPrep] at leftTyped rightTyped
    cases app with
    | beta body captured =>
      obtain ⟨bL, hL, sL⟩ := leftTyped
      obtain ⟨bR, hR, sR⟩ := rightTyped
      exact ⟨.meet bL bR, .typing_and hL hR, .sub_and2 (.sub_and11 sL) (.sub_and12 sR)⟩
    | primitive validate =>
      intro result budget validated
      cases result with
      | corrupted _ => trivial
      | some resVal =>
        obtain ⟨bL, hL, sL⟩ := leftTyped (.some resVal) validated
        obtain ⟨bR, hR, sR⟩ := rightTyped (.some resVal) validated
        exact ⟨.meet bL bR, .typing_and hL hR, .sub_and2 (.sub_and11 sL) (.sub_and12 sR)⟩

/-- A runtime value honors a function signature at `argument` whenever `argument` inhabits the domain. -/
private def valCalls (argument callee : ExeVal) (fn : FunctionType) : Prop :=
  ∀ (slot : Nat) (_argTyped : HasType argument.captured .empty argument.value.asTrm fn.inputType)
    (_slotOk : fn.runtime slot = some argument ∨ (fn.runtime slot = none ∧ ¬ usesAmbientSlot slot fn.input)),
    callResultTyped argument callee (fn.openOutput slot (fn.runtime.set slot argument))

/-- Value shapes for the call-preservation logical relation, retaining the runtime callee for functions. -/
private inductive CallShape (Member : Type 2) : Type 2 where
  | literal
  | function (callee : ExeVal)
  | member (body : Member)

/-- Observation of a member alias at depth `depth` in `Type 2`. -/
private def CallMemberObservation (depth : Nat) : Type 2 :=
  match depth with
  | 0 => PUnit.{3}
  | depth + 1 => (shape : CallShape (CallMemberObservation depth)) → Prop

/-- Observable value shape at a fixed depth for call preservation. -/
private abbrev CallObservation (depth : Nat) := CallShape (CallMemberObservation depth)

/-- Call-preservation denotation at every depth. -/
private abbrev CallDenotation := (depth : Nat) → (shape : CallObservation depth) → Prop

/-- Environment mapping lexical slots to call-preservation value shapes. -/
private abbrev CallShapeEnv := (index : Nat) → CallShape CallDenotation

/-- Project a denoted value shape to depth `depth`. -/
private def callObserve (value : CallShape CallDenotation) (depth : Nat) : CallObservation depth :=
  match value with
  | .literal => .literal
  | .function callee => .function callee
  | .member body =>
    .member (match depth with
      | 0 => .unit
      | depth + 1 => body depth)

/-- Inclusion of call-preservation observations at one depth. -/
private def callObsSubset {depth} (left right : (shape : CallObservation depth) → Prop) : Prop :=
  ∀ (shape : CallObservation depth) (_accepted : left shape), right shape

/-- Membership of a value shape in a call-preservation denotation. -/
private def callSatisfies (value : CallShape CallDenotation) (typ : CallDenotation) : Prop :=
  ∀ (depth : Nat), typ depth (callObserve value depth)

/-- Pointwise connective on call-preservation denotations. -/
private def callCombine (combine : (left right : Prop) → Prop) (left right : CallDenotation)
    (depth : Nat) (shape : CallObservation depth) : Prop :=
  combine (left depth shape) (right depth shape)

/-- Member bounds denotation in the call-preservation model. -/
private def callMemberDen (lower upper : CallDenotation) (depth : Nat) (shape : CallObservation depth) : Prop :=
  match shape with
  | .member body =>
    match depth with
    | 0 => True
    | depth + 1 => callObsSubset (lower depth) body ∧ callObsSubset body (upper depth)
  | _ => False

/-- Selection denotation in the call-preservation model. -/
private def callSelectedDen (owner : CallShape CallDenotation) (depth : Nat)
    (shape : CallObservation depth) : Prop :=
  match owner with
  | .member body => body depth shape
  | _ => False

/-- Function type denotation asserting `valCalls` on the runtime callee. -/
private def callFnDen (argument : ExeVal) (fn : FunctionType) (_depth : Nat)
    (shape : CallObservation _depth) : Prop :=
  match shape with
  | .function callee => valCalls argument callee fn
  | _ => False

/-- Interpret a syntactic type in a closure's runtime/capture scope for call preservation. -/
private def callTypMeaning (argument : ExeVal) (runtime : ExeBindings) (captured : NatBindings CompilerTyp)
    (scope : CallShapeEnv) {level} (typ : Typ level) : CallDenotation :=
  match typ with
  | .TTop => λ _ _ => True
  | .TBot => λ _ _ => False
  | .TLit => λ _ shape =>
    match shape with
    | .literal => True
    | _ => False
  | .TAnd left right =>
    callCombine And (callTypMeaning argument runtime captured scope left)
      (callTypMeaning argument runtime captured scope right)
  | .TOr left right =>
    callCombine Or (callTypMeaning argument runtime captured scope left)
      (callTypMeaning argument runtime captured scope right)
  | .TOnlyMember lower upper =>
    callMemberDen (callTypMeaning argument runtime captured scope lower)
      (callTypMeaning argument runtime captured scope upper)
  | .TFn input output => callFnDen argument ⟨runtime, ⟨level, input, captured⟩, output⟩
  | .TOnlySelection (.val (.onlyTypeDef body)) => callTypMeaning argument runtime captured scope body
  | .TOnlySelection (.val _) => λ _ _ => False
  | .TOnlySelection (.ref _ under) => callSelectedDen (scope under.sourceIndex.down)
termination_by stripDepth typ (λ _ => .only)
decreasing_by
  all_goals simp only [stripDepth]; omega

/-- Interpret a runtime value as a call-preservation shape. -/
private def callValShape (argument : ExeVal) (runtime : ExeBindings) (captured : NatBindings CompilerTyp)
    (scope : CallShapeEnv) {level} (value : Val level) : CallShape CallDenotation :=
  match value with
  | .lit _ => .literal
  | .onlyTypeDef body => .member (callTypMeaning argument runtime captured scope body)
  | .fn _ _
  | .fnPrimitive _ _ => .function ⟨level, value, runtime⟩

/-- Interpret each closure in a finite map using its own captured scope. -/
private noncomputable def callBindingShapes {Tree}
    (entries : NatBindings (Closure Tree))
    (entryShape : ∀ {index} (_value : Tree index) (_captured : NatBindings (Closure Tree))
      (_scope : CallShapeEnv), CallShape CallDenotation)
    (fallback : CallShapeEnv) (index : Nat) : CallShape CallDenotation :=
  Closure.rec_1
    (motive_1 := λ _entry => CallShape CallDenotation)
    (motive_2 := λ _entries => CallShapeEnv)
    (λ _index value captured scope => entryShape value captured scope)
    fallback
    (λ _previous key _entry prior value slot => if key = slot then value else prior slot)
    entries index

/-- Lookup in `callBindingShapes` evaluates the stored closure in its own scope. -/
private theorem callBindingShapesLookup {Tree entryShape fallback}
    (entries : NatBindings (Closure Tree)) (index : Nat) :
    callBindingShapes entries entryShape fallback index =
      (entries index).elim (fallback index)
        (λ entry => entryShape entry.value entry.captured (callBindingShapes entry.captured entryShape fallback)) := by
  induction entries with
  | empty => rfl
  | set previous key entry ih =>
    cases entry with
    | mk depth value captured =>
      change (if key = index then entryShape value captured (callBindingShapes captured entryShape fallback)
        else callBindingShapes previous entryShape fallback index) = _
      by_cases found : key = index
      · simp [NatBindings.get, found]
      · simpa [NatBindings.get, found] using ih

/-- Interpret runtime bindings for call preservation. -/
private noncomputable def callRuntimeShapes (argument : ExeVal) (runtime : ExeBindings)
    (index : Nat) : CallShape CallDenotation :=
  callBindingShapes runtime (λ value captured scope => callValShape argument captured .empty scope value)
    (λ _ => .literal) index

/-- Interpret compiler captures over a runtime for call preservation. -/
private noncomputable def callClosureShapes (argument : ExeVal) (runtime : ExeBindings)
    (captured : NatBindings CompilerTyp) (index : Nat) : CallShape CallDenotation :=
  callBindingShapes captured
    (λ value cap' scope =>
      match value with
      | .TOnlyMember _ body => .member (callTypMeaning argument runtime cap' scope body)
      | _ => .literal)
    (callRuntimeShapes argument runtime) index

/-- Interpret a semantic type in the call-preservation model. -/
private noncomputable def callSemDenotation (argument : ExeVal) (ty : SemTyp) : CallDenotation :=
  match ty with
  | .closure runtime compiled =>
    callTypMeaning argument runtime compiled.captured (callClosureShapes argument runtime compiled.captured) compiled.value
  | .meet left right => callCombine And (callSemDenotation argument left) (callSemDenotation argument right)
  | .join left right => callCombine Or (callSemDenotation argument left) (callSemDenotation argument right)

/-- Interpret a pure closure in the call-preservation model. -/
private noncomputable def callPureShape (argument : ExeVal) (pure : PureClosure) : CallShape CallDenotation :=
  match pure.value with
  | .val value =>
    callValShape argument pure.runtime pure.captured (callClosureShapes argument pure.runtime pure.captured) value
  | .ref _ under => callClosureShapes argument pure.runtime pure.captured under.sourceIndex.down

/-- Exact member shapes inhabit matching member bounds. -/
private theorem callExactMemberDen (body : CallDenotation) :
    callSatisfies (.member body) (callMemberDen body body) := by
  intro depth
  cases depth with
  | zero => trivial
  | succ depth => constructor <;> intro _ accepted <;> exact accepted

/-- Selection bounds extracted from a member-bounded owner shape. -/
private theorem callSelectedBounds {owner lower upper} (accepted : callSatisfies owner (callMemberDen lower upper))
    (depth : Nat) :
    callObsSubset (lower depth) (callSelectedDen owner depth) ∧
      callObsSubset (callSelectedDen owner depth) (upper depth) := by
  cases owner with
  | member _ => exact accepted (depth + 1)
  | _ => exact False.elim (accepted 0)

/-- Unshadowed closure shapes delegate to the runtime shape map. -/
private theorem callUnshadowedShape {argument runtime captures index} (unshadowed : captures index = none) :
    callClosureShapes argument runtime captures index = callRuntimeShapes argument runtime index := by
  rw [callClosureShapes, callBindingShapesLookup, unshadowed]; rfl

/-- Runtime lookup in `callRuntimeShapes` evaluates the bound value in its own captured environment. -/
private theorem callRuntimeFoundShape {argument runtime index val} (found : runtime index = some val) :
    callRuntimeShapes argument runtime index =
      callValShape argument val.captured .empty (callRuntimeShapes argument val.captured) val.value := by
  rw [callRuntimeShapes, callBindingShapesLookup, found]; rfl

/-- Selection denotation equals `callSelectedDen` applied to the owner's pure shape. -/
private theorem callPureSelDen (argument : ExeVal) (pure : PureClosure) :
    callSemDenotation argument (selection pure) = callSelectedDen (callPureShape argument pure) := by
  rcases pure with ⟨rt, lvl, v, cap'⟩
  cases v with
  | val w =>
    cases w with
    | onlyTypeDef body =>
      dsimp only [selection, callSemDenotation, callPureShape, callValShape, callSelectedDen]
      rw [callTypMeaning]; rfl
    | lit _
    | fn _ _
    | fnPrimitive _ _ =>
      dsimp only [selection, callSemDenotation, callPureShape, callValShape, callSelectedDen]
      rw [callTypMeaning]
      · rfl
      · intro _ h; cases h
  | ref car u =>
    dsimp only [selection, callSemDenotation, callPureShape]
    rw [callTypMeaning]

mutual

/-- Closed subtyping preserves call-preservation denotations. -/
private theorem callSubDenotes {argument context left right} (sub : Sub context left right)
    (closed : context = .empty) :
    ∀ (depth : Nat), callObsSubset (callSemDenotation argument left depth) (callSemDenotation argument right depth) := by
  match sub with
  | .sub_bot _ =>
    intro _ _ acc; dsimp only [callSemDenotation] at acc; rw [callTypMeaning] at acc; exact False.elim acc
  | .sub_top _ =>
    intro _ _ _; dsimp only [callSemDenotation]; rw [callTypMeaning]; trivial
  | .sub_lit =>
    intro _ _ acc; dsimp only [callSemDenotation] at acc ⊢; rw [callTypMeaning] at acc ⊢; exact acc
  | .sub_and11 inner => intro d s acc; exact callSubDenotes inner closed d s acc.1
  | .sub_and12 inner => intro d s acc; exact callSubDenotes inner closed d s acc.2
  | .sub_and2 l r => intro d s acc; exact ⟨callSubDenotes l closed d s acc, callSubDenotes r closed d s acc⟩
  | .sub_or21 inner => intro d s acc; exact .inl (callSubDenotes inner closed d s acc)
  | .sub_or22 inner => intro d s acc; exact .inr (callSubDenotes inner closed d s acc)
  | .sub_or1 l r => intro d s acc; exact acc.elim (callSubDenotes l closed d s) (callSubDenotes r closed d s)
  | .sub_and_open =>
    intro _ _ acc; dsimp only [callSemDenotation] at acc ⊢; rw [callTypMeaning] at acc; exact acc
  | .sub_and_close =>
    intro _ _ acc; dsimp only [callSemDenotation] at acc ⊢; rw [callTypMeaning]; exact acc
  | .sub_or_open =>
    intro _ _ acc; dsimp only [callSemDenotation] at acc ⊢; rw [callTypMeaning] at acc; exact acc
  | .sub_or_close =>
    intro _ _ acc; dsimp only [callSemDenotation] at acc ⊢; rw [callTypMeaning]; exact acc
  | .sub_or_elim _ _ _ =>
    intro _ _ acc; exact acc.2.elim (λ h => .inl ⟨acc.1, h⟩) (λ h => .inr ⟨acc.1, h⟩)
  | .sub_refl_sel lS rS lO rO same =>
    intro d s acc
    rw [callPureSelDen] at acc
    rw [callPureSelDen]
    dsimp only [callPureShape] at acc ⊢
    rw [lS, callUnshadowedShape lO] at acc
    rw [rS, callUnshadowedShape rO, ← callSameBindingDenotes same closed]
    exact acc
  | .sub_refl_sel_val (left := l) lnm _ =>
    intro _ _ acc
    rw [callPureSelDen] at acc
    cases l with
    | onlyTypeDef b => exact absurd rfl (lnm b)
    | lit _ => exact False.elim acc
    | fn _ _ => exact False.elim acc
    | fnPrimitive _ _ => exact False.elim acc
  | .sub_sel1 has =>
    intro d s acc
    rw [callPureSelDen] at acc
    exact (callSelectedBounds (by
      have h := callHasDenotes (argument := argument) has closed
      dsimp only [MemberType.asType, callSemDenotation] at h
      rw [callTypMeaning] at h
      exact h) d).2 s acc
  | .sub_sel2 has =>
    intro d s acc
    rw [callPureSelDen]
    exact (callSelectedBounds (by
      have h := callHasDenotes (argument := argument) has closed
      dsimp only [MemberType.asType, callSemDenotation] at h
      rw [callTypMeaning] at h
      exact h) d).1 s acc
  | .sub_mem lo hi =>
    intro d s acc
    dsimp only [MemberType.asType, callSemDenotation] at acc ⊢
    rw [callTypMeaning] at acc ⊢
    cases s <;> try exact acc
    cases d with
    | zero => trivial
    | succ d =>
      exact ⟨λ p h => acc.1 p (callSubDenotes lo closed d p h), λ p h => callSubDenotes hi closed d p (acc.2 p h)⟩
  | .sub_mem_meet fS sS lo hi =>
    intro d sh acc
    have fFit := callSubDenotes fS closed d sh acc.1
    have sFit := callSubDenotes sS closed d sh acc.2
    dsimp only [MemberType.asType, callSemDenotation] at fFit sFit ⊢
    rw [callTypMeaning] at fFit sFit ⊢
    cases sh <;> try exact fFit
    cases d with
    | zero => trivial
    | succ d =>
      constructor
      · intro p h
        cases callSubDenotes lo closed d p h with
        | inl hL => exact fFit.1 p hL
        | inr hR => exact sFit.1 p hR
      · intro p h
        exact callSubDenotes hi closed d p ⟨fFit.2 p h, sFit.2 p h⟩
  | .sub_all (left := l) (right := r) excluded inSub outSub =>
    subst closed
    rcases l with ⟨lRt, ⟨lN, lIn, lCap⟩, lOut⟩
    rcases r with ⟨rRt, ⟨rN, rIn, rCap⟩, rOut⟩
    intro d sh acc
    dsimp only [FunctionType.asType, callSemDenotation] at acc ⊢
    rw [callTypMeaning] at acc ⊢
    cases sh with
    | function callee =>
      intro slot argTyped slotOk
      have argTypedL : HasType argument.captured .empty argument.value.asTrm
          (FunctionType.mk lRt ⟨lN, lIn, lCap⟩ lOut).inputType :=
        .typing_sub argTyped inSub
      obtain ⟨argBase, hBaseT, hBaseCl, hBaseSub⟩ := valueBaseTyping argTyped
      let allKeys := excluded ++ bindingKeys lRt ++ bindingKeys rRt
      let fresh := max (max (max (CompilerTyp.scopeIndex ⟨lN, lIn, lCap⟩ + 1) (CompilerTyp.scopeIndex ⟨rN, rIn, rCap⟩ + 1))
        (max slot (semMaxIndex (FunctionType.mk rRt ⟨rN, rIn, rCap⟩ rOut).inputType)))
        (allKeys.foldl max 0) + 1
      have notEx : fresh ∉ excluded := λ mem => by
        have le := memLeFoldlMax (list := allKeys) (init := 0) (List.mem_append_left _ (List.mem_append_left _ mem))
        omega
      have lf : lRt fresh = none := bindingKeysNone (λ mem => by
        have le := memLeFoldlMax (list := allKeys) (init := 0) (List.mem_append_left _ (List.mem_append_right _ mem))
        omega)
      have rf : rRt fresh = none := bindingKeysNone (λ mem => by
        have le := memLeFoldlMax (list := allKeys) (init := 0) (List.mem_append_right _ mem)
        omega)
      have neSlot : fresh ≠ slot := by omega
      have hFreshL : CompilerTyp.scopeIndex ⟨lN, lIn, lCap⟩ + 1 < fresh := by omega
      have hFreshR : CompilerTyp.scopeIndex ⟨rN, rIn, rCap⟩ + 1 < fresh := by omega
      have hOut := outSub fresh notEx lf rf
      have hInFresh : substSemToSlot fresh slot argument (FunctionType.mk rRt ⟨rN, rIn, rCap⟩ rOut).inputType =
          (FunctionType.mk rRt ⟨rN, rIn, rCap⟩ rOut).inputType :=
        substSemToSlotFresh (by omega)
      have hSubst := substSubToSlot (key := fresh) (slot := slot) hBaseT hBaseCl hOut (targetCtx := .empty) (λ idx => by
        by_cases eqF : idx = fresh
        · subst idx
          simp only [↓reduceIte]
          refine ⟨rfl, λ entry found => ?_⟩
          cases Option.some.inj (by simpa [NatBindings.get] using found)
          rw [hInFresh]
          exact hBaseSub
        · simp only [eqF, ↓reduceIte, NatBindings.get, ite_eq_right (Ne.symm eqF)])
      have hRightEq : substSemToSlot fresh slot argument ((FunctionType.mk rRt ⟨rN, rIn, rCap⟩ rOut).openOutput fresh) =
          (FunctionType.mk rRt ⟨rN, rIn, rCap⟩ rOut).openOutput slot (rRt.set slot argument) := by
        rcases substOpenOutputCases (fn := ⟨rRt, ⟨rN, rIn, rCap⟩, rOut⟩) (key := fresh) (slot := slot) (argument := argument)
            hFreshR neSlot rf with ⟨eq, _⟩ | ⟨_, noOk⟩
        · exact eq
        · exact absurd slotOk noOk
      rw [hRightEq] at hSubst
      rcases substOpenOutputCases (fn := ⟨lRt, ⟨lN, lIn, lCap⟩, lOut⟩) (key := fresh) (slot := slot) (argument := argument)
          hFreshL neSlot lf with ⟨eqL, okL⟩ | ⟨eqL, _⟩
      · rw [eqL] at hSubst
        exact callResultMap (acc slot argTypedL okL) (λ h => .sub_trans h hSubst)
      · rw [eqL] at hSubst
        exact callResultMap (acc fresh argTypedL (.inr ⟨lf, notUsesAmbientSlotOfLt (by dsimp only; omega)⟩))
          (λ h => .sub_trans h hSubst)
    | _ => exact False.elim acc
  | .sub_fn_meet (left := l) (right := r) (target := t) excluded lAcc rAcc outSub =>
    subst closed
    rcases l with ⟨lRt, ⟨lN, lIn, lCap⟩, lOut⟩
    rcases r with ⟨rRt, ⟨rN, rIn, rCap⟩, rOut⟩
    rcases t with ⟨tRt, ⟨tN, tIn, tCap⟩, tOut⟩
    intro d sh acc
    obtain ⟨accL, accR⟩ := acc
    dsimp only [FunctionType.asType, callSemDenotation] at accL accR ⊢
    rw [callTypMeaning] at accL accR ⊢
    cases sh with
    | function callee =>
      intro slot argTyped slotOk
      have argTypedL : HasType argument.captured .empty argument.value.asTrm
          (FunctionType.mk lRt ⟨lN, lIn, lCap⟩ lOut).inputType :=
        .typing_sub argTyped lAcc
      have argTypedR : HasType argument.captured .empty argument.value.asTrm
          (FunctionType.mk rRt ⟨rN, rIn, rCap⟩ rOut).inputType :=
        .typing_sub argTyped rAcc
      obtain ⟨argBase, hBaseT, hBaseCl, hBaseSub⟩ := valueBaseTyping argTyped
      let allKeys := excluded ++ bindingKeys lRt ++ bindingKeys rRt ++ bindingKeys tRt
      let fresh := max (max (max (CompilerTyp.scopeIndex ⟨lN, lIn, lCap⟩ + 1)
        (max (CompilerTyp.scopeIndex ⟨rN, rIn, rCap⟩ + 1) (CompilerTyp.scopeIndex ⟨tN, tIn, tCap⟩ + 1)))
        (max slot (semMaxIndex (FunctionType.mk tRt ⟨tN, tIn, tCap⟩ tOut).inputType)))
        (allKeys.foldl max 0) + 1
      have notEx : fresh ∉ excluded := λ mem => by
        have le := memLeFoldlMax (list := allKeys) (init := 0) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ mem)))
        omega
      have lf : lRt fresh = none := bindingKeysNone (λ mem => by
        have le := memLeFoldlMax (list := allKeys) (init := 0) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ mem)))
        omega)
      have rf : rRt fresh = none := bindingKeysNone (λ mem => by
        have le := memLeFoldlMax (list := allKeys) (init := 0) (List.mem_append_left _ (List.mem_append_right _ mem))
        omega)
      have tf : tRt fresh = none := bindingKeysNone (λ mem => by
        have le := memLeFoldlMax (list := allKeys) (init := 0) (List.mem_append_right _ mem)
        omega)
      have neSlot : fresh ≠ slot := by omega
      have hFreshL : CompilerTyp.scopeIndex ⟨lN, lIn, lCap⟩ + 1 < fresh := by omega
      have hFreshR : CompilerTyp.scopeIndex ⟨rN, rIn, rCap⟩ + 1 < fresh := by omega
      have hFreshT : CompilerTyp.scopeIndex ⟨tN, tIn, tCap⟩ + 1 < fresh := by omega
      have hOut := outSub fresh notEx lf rf tf
      have hInFresh : substSemToSlot fresh slot argument (FunctionType.mk tRt ⟨tN, tIn, tCap⟩ tOut).inputType =
          (FunctionType.mk tRt ⟨tN, tIn, tCap⟩ tOut).inputType :=
        substSemToSlotFresh (by omega)
      have hSubst := substSubToSlot (key := fresh) (slot := slot) hBaseT hBaseCl hOut (targetCtx := .empty) (λ idx => by
        by_cases eqF : idx = fresh
        · subst idx
          simp only [↓reduceIte]
          refine ⟨rfl, λ entry found => ?_⟩
          cases Option.some.inj (by simpa [NatBindings.get] using found)
          rw [hInFresh]
          exact hBaseSub
        · simp only [eqF, ↓reduceIte, NatBindings.get, ite_eq_right (Ne.symm eqF)])
      have hTargetEq : substSemToSlot fresh slot argument ((FunctionType.mk tRt ⟨tN, tIn, tCap⟩ tOut).openOutput fresh) =
          (FunctionType.mk tRt ⟨tN, tIn, tCap⟩ tOut).openOutput slot (tRt.set slot argument) := by
        rcases substOpenOutputCases (fn := ⟨tRt, ⟨tN, tIn, tCap⟩, tOut⟩) (key := fresh) (slot := slot) (argument := argument)
            hFreshT neSlot tf with ⟨eq, _⟩ | ⟨_, noOk⟩
        · exact eq
        · exact absurd slotOk noOk
      dsimp only [substSemToSlot] at hSubst
      rw [hTargetEq] at hSubst
      have hCallL : callResultTyped argument callee
          (substSemToSlot fresh slot argument ((FunctionType.mk lRt ⟨lN, lIn, lCap⟩ lOut).openOutput fresh)) := by
        rcases substOpenOutputCases (fn := ⟨lRt, ⟨lN, lIn, lCap⟩, lOut⟩) (key := fresh) (slot := slot) (argument := argument)
            hFreshL neSlot lf with ⟨eqL, okL⟩ | ⟨eqL, _⟩
        · rw [eqL]; exact accL slot argTypedL okL
        · rw [eqL]; exact accL fresh argTypedL (.inr ⟨lf, notUsesAmbientSlotOfLt (by dsimp only; omega)⟩)
      have hCallR : callResultTyped argument callee
          (substSemToSlot fresh slot argument ((FunctionType.mk rRt ⟨rN, rIn, rCap⟩ rOut).openOutput fresh)) := by
        rcases substOpenOutputCases (fn := ⟨rRt, ⟨rN, rIn, rCap⟩, rOut⟩) (key := fresh) (slot := slot) (argument := argument)
            hFreshR neSlot rf with ⟨eqR, okR⟩ | ⟨eqR, _⟩
        · rw [eqR]; exact accR slot argTypedR okR
        · rw [eqR]; exact accR fresh argTypedR (.inr ⟨rf, notUsesAmbientSlotOfLt (by dsimp only; omega)⟩)
      exact callResultMap (callResultMeet hCallL hCallR) (λ h => .sub_trans h hSubst)
    | _ => exact False.elim accL
  | .sub_trans f s =>
    intro d sh acc; exact callSubDenotes s closed d sh (callSubDenotes f closed d sh acc)

/-- Closed `SameBinding` identifies runtime call shapes. -/
private theorem callSameBindingDenotes {argument context leftIndex rightIndex left right}
    (same : SameBinding context leftIndex rightIndex left right) (closed : context = .empty) :
    callRuntimeShapes argument left leftIndex = callRuntimeShapes argument right rightIndex := by
  match same with
  | .hypothetical _ _ bound => subst closed; cases bound
  | .runtime lf rf => exact (callRuntimeFoundShape lf).trans (callRuntimeFoundShape rf).symm
  | .unbound lu ru _ =>
    rw [callRuntimeShapes, callBindingShapesLookup, lu, callRuntimeShapes, callBindingShapesLookup, ru]

/-- Closed `Has` derivations inhabit the call-preservation denotation of their type. -/
private theorem callHasDenotes {argument context pure typ} (has : Has context pure typ)
    (closed : context = .empty) :
    callSatisfies (callPureShape argument pure) (callSemDenotation argument typ) := by
  match has with
  | .has_mem _ =>
    dsimp only [callPureShape, callValShape, callSemDenotation]
    rw [callTypMeaning]
    exact callExactMemberDen _
  | .has_var _ _ _ found => subst closed; cases found
  | .has_cap s _ found =>
    dsimp only [callPureShape, callSemDenotation]
    rw [s, callClosureShapes, callBindingShapesLookup, found, callTypMeaning]
    exact callExactMemberDen _
  | .has_runtime (value := v) s unsh found typed _ =>
    dsimp only [callPureShape]
    rw [s, callUnshadowedShape unsh, callRuntimeFoundShape found]
    exact callValDenotes typed rfl v.value rfl
  | .has_sub h s =>
    intro d; exact callSubDenotes s closed d _ (callHasDenotes h closed d)

/-- Closed `Calls` judgments transport a depth-0 call-preserving callee and typed argument to a typed call outcome. -/
private theorem callCallsSound {argument callee runtime context lvl argTerm argType calleeTyp result}
    (call : Calls runtime context argTerm argType calleeTyp result) (closed : context = .empty)
    (calleeDen : callSemDenotation argument calleeTyp 0
      (callObserve (callValShape argument callee.captured .empty (callRuntimeShapes argument callee.captured) callee.value) 0))
    (argTyped : HasType argument.captured .empty argument.value.asTrm argType)
    (argRef : ∀ {source : Parameters} {carrier} {under : source.Under (SerialParams lvl)}
      (_isRef : argTerm = .pure (.ref carrier under)), runtime under.sourceIndex.down = some argument) :
    callResultTyped argument callee result := by
  match call with
  | .arrow_ref _ _ _ found => subst closed; cases found
  | .arrow_runtime (value := val) (callee := calFn) slot acc found _ _ calFr =>
    subst closed
    rcases calFn with ⟨cRt, ⟨cN, cIn, cCap⟩, cOut⟩
    rcases callee with ⟨cLv, cVal, cCapRt⟩
    have eqVal : val = argument := Option.some.inj (found.symm.trans (argRef rfl))
    subst val
    dsimp only [FunctionType.asType, callSemDenotation] at calleeDen
    rw [callTypMeaning] at calleeDen
    cases cVal with
    | fn _ _
    | fnPrimitive _ _ =>
      dsimp only [callValShape, callObserve, callFnDen] at calleeDen
      exact calleeDen slot (.typing_sub argTyped acc)
        (calFr.imp_right (λ ⟨hN, hLt⟩ => ⟨hN, notUsesAmbientSlotOfLt (by omega)⟩))
    | lit _
    | onlyTypeDef _ =>
      exact False.elim calleeDen
  | .arrow (callee := calFn) acc excluded out =>
    subst closed
    rcases calFn with ⟨cRt, ⟨cN, cIn, cCap⟩, cOut⟩
    rcases callee with ⟨cLv, cVal, cCapRt⟩
    dsimp only [FunctionType.asType, callSemDenotation] at calleeDen
    rw [callTypMeaning] at calleeDen
    cases cVal with
    | fn _ _
    | fnPrimitive _ _ =>
      dsimp only [callValShape, callObserve, callFnDen] at calleeDen
      let allKeys := excluded ++ bindingKeys cRt
      let fresh := max (max (CompilerTyp.scopeIndex ⟨cN, cIn, cCap⟩ + 1) (max (semMaxIndex result) (semMaxIndex argType)))
        (allKeys.foldl max 0) + 1
      have notEx : fresh ∉ excluded := λ mem => by
        have le := memLeFoldlMax (list := allKeys) (init := 0) (List.mem_append_left _ mem)
        omega
      have calFr : cRt fresh = none := bindingKeysNone (λ mem => by
        have le := memLeFoldlMax (list := allKeys) (init := 0) (List.mem_append_right _ mem)
        omega)
      have hCall := calleeDen fresh (.typing_sub argTyped acc) (.inr ⟨calFr, notUsesAmbientSlotOfLt (by dsimp only; omega)⟩)
      obtain ⟨argBase, hBaseT, hBaseCl, hBaseSub⟩ := valueBaseTyping argTyped
      have hSubst := substSubToSlot (key := fresh) (slot := fresh) hBaseT hBaseCl (out fresh notEx calFr)
        (targetCtx := .empty) (λ idx => by
          by_cases eqF : idx = fresh
          · subst idx
            simp only [↓reduceIte]
            refine ⟨rfl, λ entry found => ?_⟩
            cases Option.some.inj (by simpa [NatBindings.get] using found)
            rw [substSemToSlotFresh (by omega)]
            exact hBaseSub
          · simp only [eqF, ↓reduceIte, NatBindings.get, ite_eq_right (Ne.symm eqF)])
      have hOpenEq : substSemToSlot fresh fresh argument ((FunctionType.mk cRt ⟨cN, cIn, cCap⟩ cOut).openOutput fresh) =
          (FunctionType.mk cRt ⟨cN, cIn, cCap⟩ cOut).openOutput fresh (cRt.set fresh argument) := by
        dsimp only [FunctionType.openOutput, CompilerTyp.instantiate, substSemToSlot, substClosureToSlot]
        have noPl : ¬ canPlaceAt fresh fresh argument cRt
            ⟨cN + 1, cOut.apply .only, cCap.set (cN + 1) (CompilerTyp.memberAlias fresh)⟩ :=
          λ p => p.1 rfl
        have usesF : usesAmbientSlot fresh
            ⟨cN + 1, cOut.apply .only, cCap.set (cN + 1) (CompilerTyp.memberAlias fresh)⟩ :=
          .inr (capturesUseSlotSplit.mpr (.inl (.inl rfl)))
        rw [ite_eq_right noPl, ite_eq_left ⟨calFr, usesF⟩]
      rw [hOpenEq, substSemToSlotFresh (by omega)] at hSubst
      exact callResultMap hCall (λ h => .sub_trans h hSubst)
    | lit _
    | onlyTypeDef _ =>
      exact False.elim calleeDen
  | .bottom =>
    dsimp only [callSemDenotation] at calleeDen
    rw [callTypMeaning] at calleeDen
    exact False.elim calleeDen
  | .narrow sub inner =>
    exact callCallsSound inner closed (callSubDenotes sub closed 0 _ calleeDen) argTyped argRef
  | .meet l r =>
    exact callResultMeet (callCallsSound l closed calleeDen argTyped argRef)
      (callCallsSound r closed calleeDen argTyped argRef)
  | .join l r =>
    cases calleeDen with
    | inl hL => exact callResultMap (callCallsSound l closed hL argTyped argRef) .sub_or21
    | inr hR => exact callResultMap (callCallsSound r closed hR argTyped argRef) .sub_or22

/-- Closed typed values inhabit the call-preservation denotation of their type. -/
private theorem callValDenotes {argument runtime context lvl term typ}
    (typed : HasType runtime context term typ) (closed : context = .empty)
    (val : Val lvl) (isVal : term = val.asTrm) :
    callSatisfies (callValShape argument runtime .empty (callRuntimeShapes argument runtime) val)
      (callSemDenotation argument typ) := by
  match typed with
  | .typing_lit _ =>
    cases Pre.AST.pure.inj isVal
    intro _; dsimp only [callValShape, callSemDenotation, uncaptured]; rw [callTypMeaning]; trivial
  | .typing_mem _ _ =>
    cases Pre.AST.pure.inj isVal
    dsimp only [callValShape, callSemDenotation, uncaptured]; rw [callTypMeaning]; exact callExactMemberDen _
  | .typing_fn (input := input) (body := body) (output := output) inSc outSc bodyTyped =>
    subst closed
    cases Pre.AST.pure.inj isVal
    intro _
    dsimp only [callValShape, callSemDenotation, uncaptured]
    rw [callTypMeaning]
    intro slot argTyped slotOk
    change ∃ base, HasType (runtime.set (lvl + 1) argument) .empty (body.apply .only) base ∧
      Sub .empty base (FunctionType.openOutput ⟨runtime, uncaptured input, output⟩ slot (runtime.set slot argument))
    obtain ⟨argBase, hBaseT, hBaseCl, hBaseSub⟩ := valueBaseTyping argTyped
    have hInClosed : Sub .empty (.closure runtime (uncaptured input))
        (sanitizeFill (lvl + 1) argument (.closure runtime (uncaptured input))) := by
      rw [sanitizeFill]
      have hId : sanitizeCompilerTyp (uncaptured input) = uncaptured input := by
        dsimp only [sanitizeCompilerTyp, uncaptured]
        rw [sanitizeCapExactId .empty, sanitizeTypExactId .empty]
      rw [hId]
      exact subClosedRt (context := .empty) ⟨.empty, inSc⟩ (λ idx val found => by
        rw [fillRtGet, fillRuntimeGet]
        by_cases h : idx = lvl + 1
        · rw [ite_eq_left h, found]; rfl
        · rw [ite_eq_right h]; exact found) true
    have hSr : ∀ (i : Nat), fillRt (lvl + 1) argument (runtime.without (lvl + 1)) i = (runtime.set (lvl + 1) argument) i := by
      intro i
      rw [fillRtGet, fillRuntimeGet, natBindingsWithoutGet]
      by_cases h : i = lvl + 1
      · subst i; simp [NatBindings.get]
      · simp [NatBindings.get, h, Ne.symm h]
    have hBody := substHasType (key := lvl + 1) hBaseT hBaseCl bodyTyped hSr (targetCtx := .empty) (λ idx => by
      by_cases eqTop : idx = lvl + 1
      · subst idx
        simp only [↓reduceIte]
        refine ⟨rfl, λ entry found => ?_⟩
        cases Option.some.inj (by simpa [NatBindings.get] using found)
        exact .sub_trans hBaseSub hInClosed
      · simp only [eqTop, ↓reduceIte, NatBindings.get, ite_eq_right (Ne.symm eqTop)])
      (Nat.le_refl _) (λ _ h => absurd rfl h)
    rw [sanitizeFill] at hBody
    have hOutId : sanitizeCompilerTyp (uncaptured (output.apply .only)) = uncaptured (output.apply .only) := by
      dsimp only [sanitizeCompilerTyp, uncaptured]
      rw [sanitizeCapExactId .empty, sanitizeTypExactId .empty]
    rw [hOutId] at hBody
    have hBridge : Sub .empty
        (.closure (fillRt (lvl + 1) argument (runtime.without (lvl + 1))) (uncaptured (output.apply .only)))
        (FunctionType.openOutput ⟨runtime, uncaptured input, output⟩ slot (runtime.set slot argument)) := by
      dsimp only [FunctionType.openOutput, uncaptured, CompilerTyp.instantiate]
      refine subScopedClosure outSc (λ idx allowed => ?_) true
      by_cases atB : idx = lvl + 1
      · subst idx
        exact .runtime (leftSlot := lvl + 1) (rightSlot := slot)
          (.inl ⟨rfl, rfl⟩) (.inr (by simp [NatBindings.get]))
          (λ _ => .runtime (value := argument) (by rw [hSr]; simp [NatBindings.get]) (by simp [NatBindings.get]))
      · have act := allowed.resolve_left atB
        simp only [closureActive, NatBindings.get] at act
        obtain ⟨vRt, hVRt⟩ : ∃ vRt, runtime idx = some vRt := by
          cases hR : runtime idx with
          | none => simp [hR] at act
          | some vRt => exact ⟨vRt, rfl⟩
        have hLeft : fillRt (lvl + 1) argument (runtime.without (lvl + 1)) idx = some vRt := by
          rw [hSr, NatBindings.get, ite_eq_right (Ne.symm atB)]; exact hVRt
        have hRight : (runtime.set slot argument) idx = some vRt := by
          by_cases eqS : slot = idx
          · subst idx
            rcases slotOk with hasArg | ⟨rtNone, _⟩
            · rw [NatBindings.get, ite_eq_left rfl, ← hasArg, hVRt]
            · rw [rtNone] at hVRt; cases hVRt
          · rw [NatBindings.get, ite_eq_right eqS]; exact hVRt
        exact .runtime (leftSlot := idx) (rightSlot := idx)
          (.inl ⟨rfl, rfl⟩) (.inl ⟨by simp [NatBindings.get, Ne.symm atB], rfl⟩)
          (λ _ => .runtime hLeft hRight)
    exact ⟨_, hBody, hBridge⟩
  | .typing_primitive output op outSc =>
    subst closed
    cases Pre.AST.pure.inj isVal
    intro _
    dsimp only [callValShape, callSemDenotation, uncaptured]
    rw [callTypMeaning]
    intro slot argTyped slotOk
    unfold callResultTyped prepareCall
    cases hArgVal : argument.value with
    | lit repr =>
      dsimp only
      intro result budget validated
      cases result with
      | corrupted _ => trivial
      | some resVal =>
        dsimp only [Return.isSafe]
        unfold validatePrimitive at validated
        obtain ⟨resolved, hRes, hRest1⟩ := withResultSome validated (by intro h; cases h)
        obtain ⟨actual, hInf, hRest2⟩ := withResultSome hRest1 (by intro h; cases h)
        cases hSub : actual.subtype (uncaptured resolved) .empty budget with
        | outOfFuel => rw [hSub] at hRest2; cases hRest2
        | yield accepted =>
          rw [hSub] at hRest2
          cases accepted with
          | false => cases hRest2
          | true =>
            cases Return.some.inj (Rec.Outcome.yield.inj hRest2)
            unfold resolveType at hRes
            have env0 : inferEnvOk runtime.asCompilerBindings runtime .empty lvl :=
              ⟨(λ _ _ f => by cases f), λ _ => ⟨rfl, rfl⟩⟩
            obtain ⟨hValTyped, hActualEx, hActualSc⟩ := inferGeneralSound budget env0 hInf
            have hActualSubResolved : Sub .empty (.closure .empty actual) (.closure .empty (uncaptured resolved)) :=
              subtypeSound (right := uncaptured resolved) hActualEx .empty (λ _ _ f => by cases f) hSub
            let fresh := max (lvl + 1) ((bindingKeys runtime).foldl max 0) + 1
            have freshRtNone : runtime fresh = none := bindingKeysNone (λ mem => by
              have le := memLeFoldlMax (init := 0) mem
              omega)
            let litCtx : NatBindings CompilerTyp := (.empty : NatBindings _).set (lvl + 1) (uncaptured (.TLit : Typ lvl))
            let freshSemCtx : NatBindings SemTyp := (.empty : NatBindings _).set fresh (.closure .empty (uncaptured (.TLit : Typ lvl)))
            let litNames : SlotMap := withSlot (λ _ => none) (lvl + 1) fresh
            have hDst : quoteDstOk litCtx freshSemCtx litNames fresh (lvl + 1) id .empty
                ((.empty : NatBindings _).set (lvl + 1) ⟨fresh⟩) .empty := by
              refine ⟨⟨?_, ?_, ?_⟩, .empty, ?_, ?_⟩
              · intro idx entry found
                by_cases eqB : lvl + 1 = idx
                · subst idx
                  cases Option.some.inj (by simpa [litCtx, NatBindings.get] using found)
                  exact .empty
                · simp [litCtx, NatBindings.get, eqB] at found
              · intro idx entry found
                by_cases eqB : lvl + 1 = idx
                · subst idx
                  cases Option.some.inj (by simpa [litCtx, NatBindings.get] using found)
                  refine ⟨fresh, .closure .empty (uncaptured (.TLit : Typ lvl)), by simp [litNames, withSlot],
                    Nat.le_refl _, by simp [freshSemCtx, NatBindings.get], ?_⟩
                  dsimp only [stripped, uncaptured]; rw [stripTyp]; exact .sub_lit
                · simp [litCtx, NatBindings.get, eqB] at found
              · intro idx sl named
                by_cases eqB : idx = lvl + 1
                · subst idx; exact ⟨uncaptured (.TLit : Typ lvl), by simp [litCtx, NatBindings.get]⟩
                · simp [litNames, withSlot, eqB] at named
              · intro idx entry found
                by_cases eqB : lvl + 1 = idx
                · subst idx
                  exact ⟨Nat.le_refl _, fresh, by simp [litNames, withSlot], by simp [NatBindings.get], rfl⟩
                · simp [litCtx, NatBindings.get, eqB] at found
              · intro sl _ semSl named
                by_cases eqB : sl = lvl + 1
                · subst sl
                  cases Option.some.inj (by simpa [litNames, withSlot] using named)
                  exact ⟨by simp [NatBindings.get], rfl⟩
                · simp [litNames, withSlot, eqB] at named
            have hImp : quoteImpOk litNames runtime runtime (lvl + 1) (captureAliases litCtx)
                ((.empty : NatBindings _).set (lvl + 1) (CompilerTyp.memberAlias fresh)) := by
              refine ⟨λ idx _ => ?_⟩
              rw [captureAliasesGet]
              by_cases eqB : lvl + 1 = idx
              · subst idx
                simp only [litCtx, NatBindings.get, ↓reduceIte]
                exact ⟨lvl + 1, fresh, rfl, by simp [litNames, withSlot], some fresh, rfl, rfl, freshRtNone⟩
              · simp only [litCtx, NatBindings.get, ite_eq_right eqB]
                exact ⟨trivial, trivial⟩
            have hQuote : Sub freshSemCtx
                (.closure .empty ⟨lvl + 1, resolved, (.empty : NatBindings _).set (lvl + 1) (CompilerTyp.memberAlias fresh)⟩)
                (FunctionType.openOutput ⟨runtime, uncaptured .TLit, output⟩ fresh) := by
              have hQ := quoteTypeImportsSound budget hDst hImp hRes false
              simpa only [directed, Bool.false_eq_true, ↓reduceIte, aliasCaptures, FunctionType.openOutput,
                CompilerTyp.instantiate, uncaptured] using hQ
            have hArgLitT : HasType argument.captured .empty argument.value.asTrm
                (.closure .empty (uncaptured (.TLit : Typ lvl))) := by
              rw [hArgVal]; exact .typing_sub (.typing_lit repr) .sub_lit
            have hSubstQuote := substSubToSlot (key := fresh) (slot := fresh) hArgLitT ⟨.empty, .lit⟩ hQuote
              (targetCtx := .empty) (λ idx => by
                by_cases eqF : idx = fresh
                · subst idx
                  simp only [↓reduceIte]
                  refine ⟨rfl, λ entry found => ?_⟩
                  cases Option.some.inj (by simpa [freshSemCtx, NatBindings.get] using found)
                  dsimp only [substSemToSlot, substClosureToSlot]
                  by_cases h1 : canPlaceAt fresh fresh argument .empty (uncaptured (.TLit : Typ lvl))
                  · exact absurd rfl h1.1
                  · rw [ite_eq_right h1]
                    by_cases h2 : (.empty : ExeBindings) fresh = none ∧
                        usesAmbientSlot fresh (uncaptured (.TLit : Typ lvl))
                    · rw [ite_eq_left h2]; exact .sub_lit
                    · rw [ite_eq_right h2]; exact .sub_lit
                · simp only [eqF, ↓reduceIte, freshSemCtx, NatBindings.get, ite_eq_right (Ne.symm eqF)])
            have hQuoteL : substSemToSlot fresh fresh argument
                (.closure .empty ⟨lvl + 1, resolved, (.empty : NatBindings _).set (lvl + 1) (CompilerTyp.memberAlias fresh)⟩) =
                .closure ((.empty : ExeBindings).set fresh argument)
                  ⟨lvl + 1, resolved, (.empty : NatBindings _).set (lvl + 1) (CompilerTyp.memberAlias fresh)⟩ := by
              dsimp only [substSemToSlot, substClosureToSlot]
              have noPl : ¬ canPlaceAt fresh fresh argument .empty
                  ⟨lvl + 1, resolved, (.empty : NatBindings _).set (lvl + 1) (CompilerTyp.memberAlias fresh)⟩ :=
                λ p => p.1 rfl
              have usesF : usesAmbientSlot fresh
                  ⟨lvl + 1, resolved, (.empty : NatBindings _).set (lvl + 1) (CompilerTyp.memberAlias fresh)⟩ :=
                .inr (capturesUseSlotSplit.mpr (.inl (.inl rfl)))
              rw [ite_eq_right noPl, ite_eq_left ⟨rfl, usesF⟩]
            have hQuoteR : substSemToSlot fresh fresh argument
                (FunctionType.openOutput ⟨runtime, uncaptured .TLit, output⟩ fresh) =
                FunctionType.openOutput ⟨runtime, uncaptured .TLit, output⟩ fresh (runtime.set fresh argument) := by
              dsimp only [FunctionType.openOutput, CompilerTyp.instantiate, uncaptured, substSemToSlot, substClosureToSlot]
              have noPl : ¬ canPlaceAt fresh fresh argument runtime
                  ⟨lvl + 1, output.apply .only, (.empty : NatBindings _).set (lvl + 1) (CompilerTyp.memberAlias fresh)⟩ :=
                λ p => p.1 rfl
              have usesF : usesAmbientSlot fresh
                  ⟨lvl + 1, output.apply .only, (.empty : NatBindings _).set (lvl + 1) (CompilerTyp.memberAlias fresh)⟩ :=
                .inr (capturesUseSlotSplit.mpr (.inl (.inl rfl)))
              rw [ite_eq_right noPl, ite_eq_left ⟨freshRtNone, usesF⟩]
            rw [hQuoteL, hQuoteR] at hSubstQuote
            have hWeakSub : Sub ((.empty : NatBindings _).set (lvl + 1) (.closure .empty (uncaptured (.TLit : Typ lvl))))
                (.closure .empty actual) (.closure .empty (uncaptured resolved)) :=
              subWeaken hActualSubResolved (λ _ _ f => by cases f)
            have hSubstAct := substSubToSlot (key := lvl + 1) (slot := lvl + 1) hArgLitT ⟨.empty, .lit⟩ hWeakSub
              (targetCtx := .empty) (λ idx => by
                by_cases eqB : idx = lvl + 1
                · subst idx
                  simp only [↓reduceIte]
                  refine ⟨rfl, λ entry found => ?_⟩
                  cases Option.some.inj (by simpa [NatBindings.get] using found)
                  dsimp only [substSemToSlot, substClosureToSlot]
                  by_cases h1 : canPlaceAt (lvl + 1) (lvl + 1) argument .empty (uncaptured (.TLit : Typ lvl))
                  · exact absurd rfl h1.1
                  · rw [ite_eq_right h1]
                    by_cases h2 : (.empty : ExeBindings) (lvl + 1) = none ∧
                        usesAmbientSlot (lvl + 1) (uncaptured (.TLit : Typ lvl))
                    · rw [ite_eq_left h2]; exact .sub_lit
                    · rw [ite_eq_right h2]; exact .sub_lit
                · simp only [eqB, ↓reduceIte, NatBindings.get, ite_eq_right (Ne.symm eqB)])
            have hActLeft : Sub .empty (.closure .empty actual)
                (substSemToSlot (lvl + 1) (lvl + 1) argument (.closure .empty actual)) := by
              dsimp only [substSemToSlot, substClosureToSlot]
              have noPl : ¬ canPlaceAt (lvl + 1) (lvl + 1) argument .empty actual := λ p => p.1 rfl
              rw [ite_eq_right noPl]
              by_cases hFl : (.empty : ExeBindings) (lvl + 1) = none ∧ usesAmbientSlot (lvl + 1) actual
              · rw [ite_eq_left hFl]
                exact subClosedRt hActualSc (λ _ _ f => by cases f) true
              · rw [ite_eq_right hFl]
                exact subClosedRt hActualSc (λ _ _ f => f) true
            have hActRight : substSemToSlot (lvl + 1) (lvl + 1) argument (.closure .empty (uncaptured resolved)) =
                .closure ((.empty : ExeBindings).set (lvl + 1) argument) (uncaptured resolved) := by
              dsimp only [substSemToSlot, substClosureToSlot, uncaptured]
              have noPl : ¬ canPlaceAt (lvl + 1) (lvl + 1) argument .empty ⟨lvl + 1, resolved, .empty⟩ := λ p => p.1 rfl
              have usesB : usesAmbientSlot (lvl + 1) ⟨lvl + 1, resolved, .empty⟩ := .inl ⟨Nat.le_refl _, rfl⟩
              rw [ite_eq_right noPl, ite_eq_left ⟨rfl, usesB⟩]
            rw [hActRight] at hSubstAct
            have hResBridge : Sub .empty
                (.closure ((.empty : ExeBindings).set (lvl + 1) argument) (uncaptured resolved))
                (.closure ((.empty : ExeBindings).set fresh argument)
                  ⟨lvl + 1, resolved, (.empty : NatBindings _).set (lvl + 1) (CompilerTyp.memberAlias fresh)⟩) := by
              refine subClosureByAgreement resolved (λ idx inSc => ?_) true
              by_cases atB : idx = lvl + 1
              · subst idx
                exact .runtime (leftSlot := lvl + 1) (rightSlot := fresh)
                  (.inl ⟨rfl, rfl⟩) (.inr (by simp [NatBindings.get]))
                  (λ _ => .runtime (value := argument) (by simp [NatBindings.get]) (by simp [NatBindings.get]))
              · have leIdx : idx ≤ lvl + 1 := inSc
                have neF : fresh ≠ idx := by omega
                exact .runtime (leftSlot := idx) (rightSlot := idx)
                  (.inl ⟨rfl, rfl⟩) (.inl ⟨by simp [NatBindings.get, Ne.symm atB], rfl⟩)
                  (sameBindingAt (by simp [NatBindings.get, Ne.symm atB, neF]))
            have hReindex : Sub .empty
                (FunctionType.openOutput ⟨runtime, uncaptured .TLit, output⟩ fresh (runtime.set fresh argument))
                (FunctionType.openOutput ⟨runtime, uncaptured .TLit, output⟩ slot (runtime.set slot argument)) := by
              dsimp only [FunctionType.openOutput, CompilerTyp.instantiate, uncaptured]
              refine subScopedClosure outSc (λ idx allowed => ?_) true
              by_cases atB : idx = lvl + 1
              · subst idx
                exact .runtime (leftSlot := fresh) (rightSlot := slot)
                  (.inr (by simp [NatBindings.get])) (.inr (by simp [NatBindings.get]))
                  (λ _ => .runtime (value := argument) (by simp [NatBindings.get]) (by simp [NatBindings.get]))
              · have act := allowed.resolve_left atB
                simp only [closureActive, NatBindings.get] at act
                obtain ⟨vRt, hVRt⟩ : ∃ vRt, runtime idx = some vRt := by
                  cases hR : runtime idx with
                  | none => simp [hR] at act
                  | some vRt => exact ⟨vRt, rfl⟩
                have neF : fresh ≠ idx := by
                  intro eq; subst eq; rw [freshRtNone] at hVRt; cases hVRt
                have hRight : (runtime.set slot argument) idx = some vRt := by
                  by_cases eqS : slot = idx
                  · subst idx
                    rcases slotOk with hasArg | ⟨rtNone, _⟩
                    · rw [NatBindings.get, ite_eq_left rfl, ← hasArg, hVRt]
                    · rw [rtNone] at hVRt; cases hVRt
                  · rw [NatBindings.get, ite_eq_right eqS]; exact hVRt
                exact .runtime (leftSlot := idx) (rightSlot := idx)
                  (.inl ⟨by simp [NatBindings.get, Ne.symm atB], rfl⟩)
                  (.inl ⟨by simp [NatBindings.get, Ne.symm atB], rfl⟩)
                  (λ _ => .runtime (by rw [NatBindings.get, ite_eq_right neF]; exact hVRt) hRight)
            exact ⟨_, hValTyped,
              .sub_trans hActLeft (.sub_trans hSubstAct (.sub_trans hResBridge (.sub_trans hSubstQuote hReindex)))⟩
    | onlyTypeDef _
    | fn _ _
    | fnPrimitive _ _ =>
      obtain ⟨repr, eq⟩ := canonicalLit argTyped
      rw [hArgVal] at eq
      cases eq
  | .typing_and l r =>
    intro d; exact ⟨callValDenotes l closed val isVal d, callValDenotes r closed val isVal d⟩
  | .typing_sub t s =>
    intro d; exact callSubDenotes s closed d _ (callValDenotes t closed val isVal d)
  | .typing_var _ _
  | .typing_runtime _ _ _
  | .typing_app _ _ _
  | .typing_app_bot _ _ => cases isVal

end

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
        result.isSafe (preservesTyping (.apply fn arg) bindings) := by
  have appTypedResult : ∀ {ty : SemTyp} (_appT : HasType bindings .empty (.apply fn arg) ty),
      callResultTyped argument callee ty := by
    intro ty appT
    have aux : ∀ (_cl : (.empty : NatBindings SemTyp) = .empty) (f a : Trm n) (_eq : (Pre.AST.apply fn arg : Trm n) = .apply f a)
        (_fSafe : preservesTyping f bindings callee) (_aSafe : preservesTyping a bindings argument),
        callResultTyped argument callee ty := by
      apply HasType.rec
        (motive_1 := λ _ _ _ _ => True)
        (motive_2 := λ _ _ _ _ _ _ => True)
        (motive_3 := λ _ _ _ _ => True)
        (motive_4 := λ _ _ _ _ _ _ _ _ => True)
        (motive_5 := λ r c {lvl} t ty _ =>
          ∀ (_cl : c = .empty) (f a : Trm lvl) (_eq : t = .apply f a)
            (_fSafe : preservesTyping f r callee) (_aSafe : preservesTyping a r argument),
            callResultTyped argument callee ty)
        (t := appT)
      case typing_app =>
        intro r c lvl f' a' cal aT res fnT argT hCall _ _ _ cl f a eq fSafe aSafe
        subst cl
        obtain ⟨rfl, rfl⟩ := Pre.AST.apply.inj eq
        exact callCallsSound hCall rfl (callValDenotes (fSafe.1 fnT) rfl callee.value rfl 0) (aSafe.1 argT) aSafe.2
      case typing_app_bot =>
        intro r c lvl f' a' cal _ argT _ _ cl f a eq _ aSafe
        subst cl
        obtain ⟨rfl, rfl⟩ := Pre.AST.apply.inj eq
        exact False.elim (notBottom (aSafe.1 argT))
      case typing_and =>
        intro _ _ _ _ _ _ _ _ ihL ihR cl f a eq fSafe aSafe
        exact callResultMeet (ihL cl f a eq fSafe aSafe) (ihR cl f a eq fSafe aSafe)
      case typing_sub =>
        intro _ _ _ _ _ _ _ sub ih _ cl f a eq fSafe aSafe
        subst cl
        exact callResultMap (ih rfl f a eq fSafe aSafe) (λ h => .sub_trans h sub)
      all_goals first
      | exact True.intro
      | intros; exact True.intro
      | intros; rename_i eq _ _; cases eq
    exact aux rfl fn arg rfl fnSafe argSafe
  cases prepared
  cases hCall : prepareCall callee argument with
  | none =>
    obtain ⟨_, appT⟩ := typed
    have hRes := appTypedResult appT
    unfold callResultTyped at hRes
    rw [hCall] at hRes
    exact hRes
  | some app =>
    cases app with
    | beta body captured =>
      intro _ appT
      have hRes := appTypedResult appT
      unfold callResultTyped at hRes
      rw [hCall] at hRes
      obtain ⟨_, hBase, hSub⟩ := hRes
      exact .typing_sub hBase hSub
    | primitive validate =>
      intro result budget validated
      cases result with
      | corrupted _ => trivial
      | some resVal =>
        refine ⟨λ appT => ?_, λ h => by cases h⟩
        have hRes := appTypedResult appT
        unfold callResultTyped at hRes
        rw [hCall] at hRes
        obtain ⟨_, hBase, hSub⟩ := hRes (.some resVal) validated
        exact .typing_sub hBase hSub

/-- Every recursive call certifies its value at each type of the input. -/
private def evalValue {n} (self : Trm n) (bindings : ExeBindings) (validationFuel : Nat)
    (typed : hasSomeType self bindings) : Rec (Return { value : ExeVal // preservesTyping self bindings value }) :=
  λ fuel =>
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    match self with
    | .pure (.val value) => .yield (.some ⟨⟨n, value, bindings⟩, ⟨λ valueTyped => valueTyped, λ h => by cases h⟩⟩)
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
            ⟨result.val, ⟨λ appTyped => result.property.1 (preserves appTyped), λ h => by cases h⟩⟩))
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
  have hLoopMono : refines (subtypeLoop self upper context less) (subtypeLoop self upper context more) := by
    intro value hit
    unfold subtypeLoop at hit ⊢
    cases hFor : (forIn (List.range' 1 less 1) ((none : Option (Rec.Outcome Bool)), ())
        (subtypeStep self upper context)).run.1 with
    | none => rw [hFor] at hit; cases hit
    | some r =>
      rw [hFor] at hit
      have hList : List.range' 1 more 1 = List.range' 1 less 1 ++ List.range' (1 + 1 * less) (more - less) 1 := by
        rw [List.range'_append, Nat.add_sub_cancel' le]
      rw [hList, (forInEarlyExit (subtypeStep self upper context) subtypeStepValid _).1 _ hFor]
      exact hit
  intro result yielded
  rw [subtypeEqLoop less] at yielded
  rw [subtypeEqLoop more]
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
          obtain ⟨attempt, hSub⟩ := subtypeLoopAttempt yielded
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
    ⟨result.val, result.property.1 hTyped⟩))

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
