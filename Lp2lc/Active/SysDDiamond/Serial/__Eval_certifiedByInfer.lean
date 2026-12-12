import Batteries.Tactic.OpenPrivate

import «Lp2lc».Active.SysDDiamond.Serial.Infer

namespace Lp2lc.Active.SysDDiamond.AST

open Lp2lc.Active.Util

open private CompilerTyp.memberAlias CompilerTyp.mergeTypes CompilerTyp.instantiate
  lattice quoteType resolveType from Lp2lc.Active.SysDDiamond.Serial.Infer

namespace CertifiedByInfer

/-- Each captured binding is an exact member whose own captures obey the same restriction. -/
inductive ExactCapturesBindings : (bindings : NatBindings CompilerTyp) → Prop where
  | empty : ExactCapturesBindings .empty
  | set {bindings index n captured} {typ : Typ n}
      (previous : ExactCapturesBindings bindings) (entry : ExactCapturesBindings captured) :
      ExactCapturesBindings (bindings.set index ⟨n, .TOnlyMember typ typ, captured⟩)

def ExactCaptures (typ : CompilerTyp) : Prop := ExactCapturesBindings typ.captured

private def uncaptured {n} (typ : Typ n) : CompilerTyp := ⟨n, typ, .empty⟩

private abbrev SerialParams (n : Nat) : Parameters := { B := String, I := .Serial, index := ⟨n⟩ }

/-- The pure expression and its type bindings used to interpret a selection. -/
structure PureClosure where
  n : Nat
  value : Pure n
  captured : NatBindings CompilerTyp

private def selection (pure : PureClosure) : CompilerTyp :=
  ⟨pure.n, .TOnlySelection pure.value, pure.captured⟩

private structure FunctionType where
  input : CompilerTyp
  output : Binder input.n .typ

private def FunctionType.asType (self : FunctionType) : CompilerTyp :=
  { self.input with value := .TFn self.input.value self.output }

private def FunctionType.openOutput (self : FunctionType) (replacement : CompilerTyp) : CompilerTyp :=
  CompilerTyp.instantiate ⟨self.input.n + 1, self.output.apply .only, self.input.captured⟩ replacement

mutual

inductive Sub : (context : NatBindings CompilerTyp) → (left right : CompilerTyp) → Prop where
  | sub_bot {context n captured} (right : CompilerTyp) : Sub context ⟨n, .TBot, captured⟩ right
  | sub_top {context n captured} (left : CompilerTyp) : Sub context left ⟨n, .TTop, captured⟩
  | sub_lit {context n m captured captured'} : Sub context ⟨n, .TLit, captured⟩ ⟨m, .TLit, captured'⟩
  | sub_and11 {context n captured right} {first second : Typ n} (left : Sub context ⟨n, first, captured⟩ right) :
      Sub context ⟨n, .TAnd first second, captured⟩ right
  | sub_and12 {context n captured right} {first second : Typ n} (left : Sub context ⟨n, second, captured⟩ right) :
      Sub context ⟨n, .TAnd first second, captured⟩ right
  | sub_and2 {context n captured left} {first second : Typ n}
      (toFirst : Sub context left ⟨n, first, captured⟩) (toSecond : Sub context left ⟨n, second, captured⟩) :
      Sub context left ⟨n, .TAnd first second, captured⟩
  | sub_or21 {context n captured left} {first second : Typ n} (right : Sub context left ⟨n, first, captured⟩) :
      Sub context left ⟨n, .TOr first second, captured⟩
  | sub_or22 {context n captured left} {first second : Typ n} (right : Sub context left ⟨n, second, captured⟩) :
      Sub context left ⟨n, .TOr first second, captured⟩
  | sub_or1 {context n captured right} {first second : Typ n}
      (fromFirst : Sub context ⟨n, first, captured⟩ right) (fromSecond : Sub context ⟨n, second, captured⟩ right) :
      Sub context ⟨n, .TOr first second, captured⟩ right
  | sub_or_elim {context} (left first second : CompilerTyp) :
      Sub context (CompilerTyp.mergeTypes false left (CompilerTyp.mergeTypes true first second))
        (CompilerTyp.mergeTypes true (CompilerTyp.mergeTypes false left first)
          (CompilerTyp.mergeTypes false left second))
  | sub_refl_sel {context n m index captured captured'} {source source' : Parameters}
      {carrier : source.TRef} {carrier' : source'.TRef}
      {under : source.Under (SerialParams n)} {under' : source'.Under (SerialParams m)}
      (leftIndex : under.sourceIndex.down = index) (rightIndex : under'.sourceIndex.down = index)
      (leftOpen : captured index = none) (rightOpen : captured' index = none)
      (bound : ∃ typ, context index = some typ) :
      Sub context (selection ⟨n, .ref carrier under, captured⟩) (selection ⟨m, .ref carrier' under', captured'⟩)
  | sub_sel1 {context pure n captured} {lower upper : Typ n}
      (member : Has context pure ⟨n, .TOnlyMember lower upper, captured⟩) :
      Sub context (selection pure) ⟨n, upper, captured⟩
  | sub_sel2 {context pure n captured} {lower upper : Typ n}
      (member : Has context pure ⟨n, .TOnlyMember lower upper, captured⟩) :
      Sub context ⟨n, lower, captured⟩ (selection pure)
  | sub_mem {context n m captured captured'} {leftLower leftUpper : Typ n} {rightLower rightUpper : Typ m}
      (lower : Sub context ⟨m, rightLower, captured'⟩ ⟨n, leftLower, captured⟩)
      (upper : Sub context ⟨n, leftUpper, captured⟩ ⟨m, rightUpper, captured'⟩) :
      Sub context ⟨n, .TOnlyMember leftLower leftUpper, captured⟩ ⟨m, .TOnlyMember rightLower rightUpper, captured'⟩
  | sub_mem_meet {context left right m n k leftCaptured rightCaptured captured}
      {leftLower leftUpper : Typ m} {rightLower rightUpper : Typ n} {lower upper : Typ k}
      (first : Sub context left ⟨m, .TOnlyMember leftLower leftUpper, leftCaptured⟩)
      (second : Sub context right ⟨n, .TOnlyMember rightLower rightUpper, rightCaptured⟩)
      (lowerBound : Sub context ⟨k, lower, captured⟩
        (CompilerTyp.mergeTypes true ⟨m, leftLower, leftCaptured⟩ ⟨n, rightLower, rightCaptured⟩))
      (upperBound : Sub context
        (CompilerTyp.mergeTypes false ⟨m, leftUpper, leftCaptured⟩ ⟨n, rightUpper, rightCaptured⟩)
        ⟨k, upper, captured⟩) :
      Sub context (CompilerTyp.mergeTypes false left right) ⟨k, .TOnlyMember lower upper, captured⟩
  | sub_all {context} {left right : FunctionType} (excluded : List Nat)
      (input : Sub context right.input left.input)
      (output : ∀ (fresh : Nat) (_available : fresh ∉ excluded),
        let alias := CompilerTyp.memberAlias fresh
        Sub (context.set fresh right.input) (left.openOutput alias) (right.openOutput alias)) :
      Sub context left.asType right.asType
  /-- Restrict both functions to the same target domain before intersecting their outputs. -/
  | sub_fn_meet {context} {left right target : FunctionType} (excluded : List Nat)
      (leftAccepts : Sub context target.input left.input) (rightAccepts : Sub context target.input right.input)
      (output : ∀ (fresh : Nat) (_available : fresh ∉ excluded),
        let alias := CompilerTyp.memberAlias fresh
        Sub (context.set fresh target.input)
          (CompilerTyp.mergeTypes false (left.openOutput alias) (right.openOutput alias)) (target.openOutput alias)) :
      Sub context (CompilerTyp.mergeTypes false left.asType right.asType) target.asType
  | sub_trans {context left middle right} (first : Sub context left middle) (second : Sub context middle right) :
      Sub context left right

inductive Has : (context : NatBindings CompilerTyp) → (pure : PureClosure) → (typ : CompilerTyp) → Prop where
  | has_mem {context n captured} (typ : Typ n) :
      Has context ⟨n, .val (.onlyTypeDef typ), captured⟩ ⟨n, .TOnlyMember typ typ, captured⟩
  | has_var {context n captured index typ source} {carrier : Parameters.TRef source}
      {under : source.Under (SerialParams n)}
      (slot : under.sourceIndex.down = index) (unshadowed : captured index = none)
      (found : context index = some typ) : Has context ⟨n, .ref carrier under, captured⟩ typ
  | has_cap {context n m captured captured' index source} {carrier : Parameters.TRef source}
      {under : source.Under (SerialParams n)} {typ : Typ m}
      (slot : under.sourceIndex.down = index) (exact : ExactCapturesBindings captured')
      (found : captured index = some ⟨m, .TOnlyMember typ typ, captured'⟩) :
      Has context ⟨n, .ref carrier under, captured⟩ ⟨m, .TOnlyMember typ typ, captured'⟩
  | has_sub {context pure left right} (has : Has context pure left) (sub : Sub context left right) :
      Has context pure right

end

private def resolves {n} (annotation resolved : Typ n) (bindings : CompilerBindings) : Prop :=
  ∃ fuel, resolveType annotation bindings fuel = .yield (some resolved)

private def quotes {n} (source : CompilerTyp) (context : NatBindings CompilerTyp) (target : Typ n) : Prop :=
  ExactCaptures source ∧ ∃ fuel, quoteType source none context n id .empty fuel = .yield (some target)

private def callOutput {n} (fnType : FunctionType) (bindings : CompilerBindings) (arg : Trm n)
    (argType : CompilerTyp) (output : Typ n) : Prop :=
  let alias := match arg with
    | .pure (.ref _ under) => (bindings.types under.sourceIndex.down).map (λ _entry => under.sourceIndex.down)
    | _ => none
  let replacement := (alias.map CompilerTyp.memberAlias).getD argType
  ExactCaptures fnType.input ∧ ExactCaptures argType ∧
    ∃ fuel, quoteType (fnType.openOutput replacement) none bindings.types n id .empty fuel
      (if alias.isNone then some (fnType.input.n + 1) else none) = .yield (some output)

private inductive Calls {n} (bindings : CompilerBindings) (arg : Trm n) (argType : CompilerTyp) :
    (callee : CompilerTyp) → (result : Typ n) → Prop where
  | arrow {callee result} (accepts : Sub bindings.types argType callee.input)
      (output : callOutput callee bindings arg argType result) : Calls bindings arg argType callee.asType result
  | bottom {m captured} : Calls bindings arg argType ⟨m, .TBot, captured⟩ .TBot
  | narrow {callee accepted result} (sub : Sub bindings.types callee accepted)
      (call : Calls bindings arg argType accepted result) : Calls bindings arg argType callee result
  | meet {callee first second} (left : Calls bindings arg argType callee first)
      (right : Calls bindings arg argType callee second) :
      Calls bindings arg argType callee (lattice false first second)
  | join {m captured} {left right : Typ m} {first second}
      (leftCall : Calls bindings arg argType ⟨m, left, captured⟩ first)
      (rightCall : Calls bindings arg argType ⟨m, right, captured⟩ second) :
      Calls bindings arg argType ⟨m, .TOr left right, captured⟩ (lattice true first second)

inductive HasType : (bindings : CompilerBindings) → {n : Nat} → (term : Trm n) → (typ : CompilerTyp) → Prop where
  | typing_lit {bindings n} (repr : String) :
      HasType bindings (Val.asTrm (.lit repr : Val n)) (uncaptured (.TLit : Typ n))
  | typing_mem {bindings n} {annotation typ : Typ n} (resolved : resolves annotation typ bindings) :
      HasType bindings (Val.asTrm (.onlyTypeDef annotation)) (uncaptured (.TOnlyMember typ typ))
  | typing_fn {bindings n} {annotation input : Typ n} {body : Binder n .trm} {actual output}
      (resolved : resolves annotation input bindings)
      (bodyTyped : HasType (bindings.set (n + 1) (uncaptured input)) (body.apply .only) actual)
      (quoted : quotes actual (bindings.set (n + 1) (uncaptured input)).types output) :
      HasType bindings (Val.asTrm (.fn annotation body)) (uncaptured (.TFn input (.mk (λ _carrier => output))))
  | typing_primitive {bindings n} {annotation : Binder n .typ} {output} (op : (repr : String) → Val n)
      (resolved : resolves (annotation.apply .only) output (bindings.set (n + 1) (uncaptured (.TLit : Typ n)))) :
      HasType bindings (Val.asTrm (.fnPrimitive annotation op)) (uncaptured (.TFn .TLit (.mk (λ _carrier => output))))
  | typing_var {bindings n source} {carrier : Parameters.TRef source}
      {under : source.Under (SerialParams n)} {actual} {output : Typ n}
      (found : bindings.types under.sourceIndex.down = some actual) (quoted : quotes actual bindings.types output) :
      HasType bindings (.pure (.ref carrier under)) (uncaptured output)
  | typing_runtime {bindings n source} {carrier : Parameters.TRef source}
      {under : source.Under (SerialParams n)} {value actual} {output : Typ n}
      (unshadowed : bindings.types under.sourceIndex.down = none)
      (found : bindings.runtime under.sourceIndex.down = some value)
      (typed : HasType value.captured value.value.asTrm actual) (quoted : quotes actual bindings.types output) :
      HasType bindings (.pure (.ref carrier under)) (uncaptured output)
  | typing_app {bindings n} {fn arg : Trm n} {callee argType result}
      (fnTyped : HasType bindings fn callee) (argTyped : HasType bindings arg argType)
      (call : Calls bindings arg argType callee result) : HasType bindings (.apply fn arg) (uncaptured result)
  | typing_app_bot {bindings n} {fn arg : Trm n} {callee}
      (fnTyped : HasType bindings fn callee) (argTyped : HasType bindings arg (uncaptured (.TBot : Typ n))) :
      HasType bindings (.apply fn arg) (uncaptured (.TBot : Typ n))
  | typing_and {bindings n} {term : Trm n} {first second}
      (left : HasType bindings term first) (right : HasType bindings term second) :
      HasType bindings term (CompilerTyp.mergeTypes false first second)
  | typing_sub {bindings n} {term : Trm n} {left right}
      (typed : HasType bindings term left) (sub : Sub bindings.types left right) : HasType bindings term right

abbrev CertifiedVal (typ : CompilerTyp) := { value : ExeVal // HasType value.captured value.value.asTrm typ }

abbrev Result (typ : CompilerTyp) := Rec (Return (CertifiedVal typ))

variable {n m fuel} {typ : CompilerTyp} {cap : ExeBindings} {val : Val n}
  {capT : NatBindings CompilerTyp}

theorem subtypeSound {left right context}
    (leftExact : ExactCaptures left) (rightExact : ExactCaptures right)
    (contextExact : ∀ (index : Nat) (entry : CompilerTyp) (_found : context index = some entry), ExactCaptures entry)
    (accepted : left.subtype right context fuel = .yield true) : Sub context left right := sorry

/-- Inference using runtime imports starts with an empty hypothetical context. -/
theorem inferSound {self : Trm n} (inferred : self.infer cap fuel = .yield (some typ)) :
    HasType cap self typ := sorry

theorem notBottom : ¬ HasType cap.asCompilerBindings val.asTrm ⟨m, .TBot, capT⟩ := sorry

theorem canonicalLit (typed : HasType cap.asCompilerBindings val.asTrm ⟨m, .TLit, capT⟩) :
    ∃ repr, val = .lit repr := sorry

theorem canonicalMember {lower upper}
    (typed : HasType cap.asCompilerBindings val.asTrm ⟨m, .TOnlyMember lower upper, capT⟩) :
    ∃ body, val = .onlyTypeDef body := sorry

theorem canonicalFn {input output}
    (typed : HasType cap.asCompilerBindings val.asTrm ⟨m, .TFn input output, capT⟩) :
    (∃ input' body, val = .fn input' body) ∨ (∃ output' op, val = .fnPrimitive output' op) := sorry

private abbrev RuntimeResult := Option (Return ExeVal)

private def validatePrimitive {n} (output : Binder n .typ) (op : (input : String) → Val n)
    (repr : String) (captured : ExeBindings) : Rec RuntimeResult := λ fuel =>
  (resolveType (output.apply .only) (captured.asCompilerBindings.set (n + 1) ⟨n, .TLit, .empty⟩) fuel).flatMap (λ
    | none => .yield none
    | some resolved =>
      let value := op repr
      let malformed := some (.corrupted .malformedFnPrimitive)
      (value.asTrm.infer captured.asCompilerBindings fuel).flatMap (λ
        | none => .yield malformed
        | some actual => (actual.subtype ⟨n + 1, resolved, .empty⟩ .empty fuel).map (λ accepted =>
          if accepted then some (.some ⟨n, value, captured⟩) else malformed)))

private inductive Application : Type 2 where
  | beta {n : Nat} (body : Trm n) (bindings : ExeBindings)
  | primitive (validate : Rec RuntimeResult)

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
    Rec (Option (Return ExeVal)) := λ fuel =>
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
        | some (.primitive validate) => validate validationFuel
        | none => .yield none))
termination_by structural fuel => fuel

private def preservesTyping {n} (self : Trm n) (bindings : ExeBindings) (value : ExeVal) : Prop :=
  ∀ {typ}, (typed : HasType bindings self typ) → HasType value.captured value.value.asTrm typ

private abbrev hasSomeType {n} (self : Trm n) (bindings : ExeBindings) : Prop := ∃ typ, HasType bindings self typ

private theorem lookupPreserves {bindings : ExeBindings} {source : Parameters} {carrier : source.TRef}
    {under : source.Under (SerialParams n)} {found}
    (lookup : bindings under.sourceIndex.down = found) (typed : hasSomeType (.pure (.ref carrier under)) bindings) :
    found.elim False (preservesTyping (.pure (.ref carrier under)) bindings) := sorry

private theorem applyParts {fn arg : Trm n} {bindings : ExeBindings} (typed : hasSomeType (.apply fn arg) bindings) :
    hasSomeType fn bindings ∧ hasSomeType arg bindings := sorry

/-- Typed operands determine a runtime call and preserve the application type through beta or primitive validation. -/
private theorem applyPreserves {fn arg : Trm n} {bindings : ExeBindings} {callee argument call}
    (fnSafe : preservesTyping fn bindings callee)
    (argSafe : preservesTyping arg bindings argument)
    (prepared : prepareCall callee argument = call) (typed : hasSomeType (.apply fn arg) bindings) :
    match (generalizing := false) call with
    | none => False
    | some (.beta body captured) =>
      ∀ (typ : CompilerTyp) (_typed : HasType bindings (.apply fn arg) typ), HasType captured body typ
    | some (.primitive validate) =>
      ∀ (result : RuntimeResult) {budget} (_validated : validate budget = .yield result),
        match (generalizing := false) result with
        | none => False
        | some (.corrupted _) => True
        | some (.some value) => preservesTyping (.apply fn arg) bindings value := sorry

/-- Every recursive call certifies its value for all typings of its input. -/
private def evalValue {n} (self : Trm n) (bindings : ExeBindings) (validationFuel : Nat)
    (typed : hasSomeType self bindings) : Rec (Return { value : ExeVal // preservesTyping self bindings value }) :=
  λ fuel =>
  match fuel with
  | 0 => .outOfFuel
  | fuel + 1 =>
    match self with
    | .pure (.val value) => .yield (.some ⟨⟨n, value, bindings⟩, λ valueTyped => valueTyped⟩)
    | .pure (.ref carrier under) =>
      let found := bindings under.sourceIndex.down
      match found, lookupPreserves (carrier := carrier) (found := found) rfl typed with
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
          (evalValue body captured validationFuel (typed.imp preserves) fuel).map (·.map (λ result =>
            ⟨result.val, λ {appType} appTyped => result.property (preserves appType appTyped)⟩))
        | some (.primitive validate), preserves =>
          match validated : validate validationFuel with
          | .outOfFuel => .outOfFuel
          | .yield none => False.elim (preserves none validated)
          | .yield (some (.corrupted reason)) => .yield (.corrupted reason)
          | .yield (some (.some value)) => .yield (.some ⟨value, preserves (some (.some value)) validated⟩)))
termination_by structural fuel => fuel

end CertifiedByInfer

/-- Evaluate a successfully inferred term and carry its typing through each CBV step. -/
def eval_certified {n} (self : Trm n) (bindings : ExeBindings := .empty) {inferFuel typ}
    (hInfer : self.infer bindings inferFuel = .yield (some typ)) : CertifiedByInfer.Result typ := λ fuel =>
  let hTyped := CertifiedByInfer.inferSound hInfer
  (CertifiedByInfer.evalValue self bindings (max inferFuel fuel) ⟨typ, hTyped⟩ fuel).map (·.map (λ result =>
    ⟨result.val, result.property hTyped⟩))

variable {n inferFuel fuel} {typ} {self : Trm n} {bindings : ExeBindings}

theorem eval_certified_monotone (hInfer : self.infer bindings inferFuel = .yield (some typ)) :
    (self.eval_certified bindings hInfer).Monotone := sorry

theorem eval_certified_erases (hInfer : self.infer bindings inferFuel = .yield (some typ)) :
    (self.eval_certified bindings hInfer fuel).map (λ result => some (result.map Subtype.val)) =
      CertifiedByInfer.evalCBV self bindings (max inferFuel fuel) fuel := sorry

end Lp2lc.Active.SysDDiamond.AST
