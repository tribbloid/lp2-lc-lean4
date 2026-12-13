import Batteries.Tactic.OpenPrivate

import «Lp2lc».Active.SysDDiamond.Serial.Infer

namespace Lp2lc.Active.SysDDiamond.AST

open Lp2lc.Active.Util

open private CompilerTyp.scopeIndex CompilerTyp.memberAlias CompilerTyp.instantiate resolveType withResult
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

theorem notBottom : ¬ HasType cap .empty val.asTrm (.closure rt ⟨m, .TBot, capT⟩) := sorry

theorem canonicalLit (typed : HasType cap .empty val.asTrm (.closure rt ⟨m, .TLit, capT⟩)) :
    ∃ repr, val = .lit repr := sorry

theorem canonicalMember {lower upper}
    (typed : HasType cap .empty val.asTrm (.closure rt ⟨m, .TOnlyMember lower upper, capT⟩)) :
    ∃ body, val = .onlyTypeDef body := sorry

theorem canonicalFn {input output}
    (typed : HasType cap .empty val.asTrm (.closure rt ⟨m, .TFn input output, capT⟩)) :
    (∃ input' body, val = .fn input' body) ∨ (∃ output' op, val = .fnPrimitive output' op) := sorry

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
    (self.eval_certified bindings hInfer).Monotone := sorry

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
