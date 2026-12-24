import «Lp2lc».Active.SysDDiamond.Hash
import «Lp2lc».Active.SysDDiamond.Serial.Infra
import «Tests».SysDDiamond.TypDemo

namespace Tests.SysDDiamond.Sanity

open Lp2lc.Active.SysDDiamond Lp2lc.Active.Util

namespace Trm

section
variable {serial}

private def lambda (input : Typ serial) (output : Typ (serial + 1))
    (body : (x : IndexEncoding.SerialProxy (serial + 1)) → Trm (serial + 1)) : Trm serial :=
  .pure (.val (.fn input (.mk (λ _ => output)) (.mk body)))

private def curried (input : Typ serial) (parameter : Typ (serial + 1)) (result : Typ (serial + 2))
    (body : (x : IndexEncoding.SerialProxy (serial + 1)) → (y : IndexEncoding.SerialProxy (serial + 2)) →
      Trm (serial + 2)) : Trm serial :=
  lambda input (Typ.arrow parameter result) (λ x => lambda parameter result (body x))

private def outerRef (x : IndexEncoding.SerialProxy serial) : Lp2lc.Active.SysDDiamond.Pure (serial + 1) :=
  .ref (P' := { B := String, I := .Serial, index := ⟨serial⟩ }) x (.lower .same)

private def identityFn (typ : {innerSerial : Nat} → Typ innerSerial) : Trm serial :=
  lambda typ typ (λ x => .pure (.ref x .same))

/-- The innermost parameter's `x.Type` in a serial result annotation. -/
private def selected : Typ (serial + 1) := .TOnlySelection (.ref (IndexEncoding.SerialProxy.only) .same)

end

/-- With `x` in slot one and a second parameter in scope, `(y: x.Type) => y` still refers to `x`. -/
private def capturedIdentity : Typ 2 × Trm 2 :=
  let input : Typ 2 := .TOnlySelection (outerRef .only)
  let output : Typ 3 := .TOnlySelection
    (.ref (P' := { B := String, I := .Serial, index := ⟨1⟩ }) .only (.lower (.lower .same)))
  (Typ.arrow input output, lambda input output (λ y => .pure (.ref y .same)))

def primitiveIdFn : Trm := Val.idFn.asTrm

def primitiveIdFnOnFalse : Trm := .apply primitiveIdFn vFalse.asTrm

def get1st : Trm :=
  curried .TLit .TLit .TLit (λ first _ => .pure (outerRef first))

def get2nd : Trm := curried .TLit .TLit .TLit (λ _ y => .pure (.ref y .same))

def get1stOnFalse : Trm := .apply get1st vFalse.asTrm

def get1stOnTuple : Trm := .apply get1stOnFalse vTrue.asTrm

def get2ndOnTuple : Trm := .apply (.apply get2nd vFalse.asTrm) vTrue.asTrm

def primitiveTrueFn : Trm := lambda .TLit .TLit (λ _ => .pure (.val (.lit bTrue)))

def primitiveTrueFnOnFalse : Trm := .apply primitiveTrueFn vFalse.asTrm

def higherOrderId : Trm := identityFn Typ.idFn

def higherOrderApplication : Trm := .apply (.apply higherOrderId primitiveIdFn) vFalse.asTrm

def primitiveLiteralIdFn : Trm := .pure (.val (.fnPrimitive (.mk (λ _ => .TLit)) .lit))

def primitiveLiteralIdFnOnFalse : Trm := .apply primitiveLiteralIdFn vFalse.asTrm

def primitiveFirstFnOnTuple : Trm :=
  let primitive : Trm := .pure (.val (.fnPrimitive (.mk (λ _ => Typ.idFn))
    (λ first => .fnPrimitive (.mk (λ _ => .TLit)) (λ _ => .lit first))))
  .apply (.apply primitive vFalse.asTrm) vTrue.asTrm

namespace Malformed

def WrongTIn : Trm := .apply primitiveIdFn primitiveIdFn

def ContainWrongTIn : Trm := .apply WrongTIn vFalse.asTrm

def applyLit1 : Trm := .apply vFalse.asTrm vTrue.asTrm

def applyLit2 : Trm := .apply primitiveIdFnOnFalse vTrue.asTrm

def applyLitToApplication : Trm := .apply vFalse.asTrm primitiveIdFnOnFalse

def wrongNestedTIn : Trm := .apply higherOrderId get1st

def primitiveLiteralIdFnOnFn : Trm := .apply primitiveLiteralIdFn primitiveIdFn

end Malformed

namespace InDSub

def boolType : Trm := .pure (.val (.onlyTypeDef .TLit))

def fnType : Trm := .pure (.val (.onlyTypeDef Typ.idFn))

def boundedId : Trm := identityFn Typ.InDSub.boundedMember

def boundedApplication : Trm := .apply boundedId boolType

def selectedId : Trm := identityFn Typ.InDSub.selectedBool

def selectedApplication : Trm := .apply selectedId vFalse.asTrm

def selectedFnId : Trm := identityFn Typ.InDSub.selectedFn

def selectedFnApplication : Trm := .apply (.apply selectedFnId primitiveIdFn) vTrue.asTrm

def dependentId : Trm :=
  curried Typ.InDSub.abstractMember selected (.TOnlySelection (outerRef .only)) (λ _ y => .pure (.ref y .same))

def dependentApplication : Trm := .apply (.apply dependentId boolType) vFalse.asTrm

def dependentType : Trm :=
  lambda Typ.InDSub.abstractMember (.TOnlyMember selected selected)
    (λ x => .pure (.val (.onlyTypeDef (.TOnlySelection (.ref x .same)))))

def dependentTypeApplication : Trm := .apply dependentType boolType

def dependentFnTypeApplication : Trm := .apply dependentType fnType

def capturedId : Trm :=
  curried Typ.InDSub.abstractMember Typ.InDSub.abstractMember capturedIdentity.1 (λ _ _ => capturedIdentity.2)

def capturedApplication : Trm := .apply (.apply (.apply capturedId boolType) fnType) vFalse.asTrm

def capturedFnApplication : Trm := .apply (.apply (.apply capturedId fnType) boolType) primitiveIdFn

def boundedDependentId : Trm :=
  curried Typ.InDSub.boundedMember selected .TLit (λ _ value => .pure (.ref value .same))

def boundedDependentApplication : Trm := .apply (.apply boundedDependentId boolType) vTrue.asTrm

section instantiate

open Lean (toJson)

/-- Follow the open selection in the result of `keep` to its typed argument binding. -/
private def delayedArgument (argument : CompilerPure) : Option CompilerPure := do
  let keep : CompilerTyp := ⟨0, Typ.InDSub.dependentId, .empty⟩
  let result ← keep.instantiate argument
  let .TFn (.TOnlySelection (.ref _ parameter)) _ := result.value | none
  let .inl entry ← result.captured parameter.sourceIndex.down | none
  let .TOnlyMember .TBot .TTop := entry.typ.value | none
  entry.argument

-- The caller's first parameter and the callee's formal both occupy slot one.
#guard Id.run do
  let .pure (.val first) := boolType | return false
  let .pure (.val second) := fnType | return false
  let imports : ExeBindings := .set (.set .empty 1 ⟨0, first, .empty⟩) 2 ⟨0, second, .empty⟩
  let resolves (path : Lp2lc.Active.SysDDiamond.Pure 2) (expected : Val) := Id.run do
    let some ⟨2, .ref _ source, caller⟩ := delayedArgument ⟨2, path, imports⟩ | return false
    let some (.inr actual) := caller source.sourceIndex.down | return false
    return astBEq actual.value expected toJson toJson
  return resolves (outerRef .only) first && resolves (.ref IndexEncoding.SerialProxy.only .same) second

-- The value `new { type Type = x.Type }` captures the abstract parameter, before its own slot exists.
#guard Id.run do
  let .pure (.val (.fn input _ body)) := dependentType | return false
  let .pure value := body.apply .only | return false
  let ctx := (CompilerCtx.extend .empty input).extend Typ.InDSub.abstractMember (some value)
  let some ⟨_, some saved⟩ := ctx 2 | return false
  let some ⟨1, .val (.onlyTypeDef (.TOnlySelection (.ref _ outer))), caller⟩ := delayedArgument saved | return false
  let some (.inl parameter) := caller outer.sourceIndex.down | return false
  return parameter.argument.isNone && (caller 2).isNone

end instantiate

namespace Malformed

def applyTypeDef : Trm := .apply boolType vFalse.asTrm

def wrongMember : Trm := .apply boundedId (.pure (.val (.onlyTypeDef .TTop)))

def wrongSelectedArgument : Trm := .apply selectedId boolType

def wrongSelectedFnArgument : Trm := .apply selectedFnId vFalse.asTrm

def wrongDependentArgument : Trm := .apply (.apply dependentId boolType) boolType

end Malformed

end InDSub

namespace InSysDDiamond

open Typ.InSysDDiamond

private def callWith (callee : Typ) (parameter : Typ 1) (result : Typ 2)
    (argument : (arg : Trm 2) → Trm 2 := id) : Trm :=
  curried callee parameter result (λ f x => .apply (.pure (outerRef f)) (argument (.pure (.ref x .same))))

def applyAndLeft : Trm := callWith fnAnd .TLit b1

def applyAndRight : Trm := callWith fnAnd Typ.idFn b2

def applyAndBoth : Trm := callWith fnAnd aAnd (.TAnd b1 b2)

def applyOrBoth : Trm := callWith fnOr aAnd (.TOr b1 b2)

def applyDepAnd : Trm := callWith depAnd mAnd (.TAnd selected b2)

def applyDepOr : Trm := callWith depOr mAnd (.TOr selected b2)

def bottomMeet : Trm := identityFn (.TAnd .TBot m1)

private def callComputed (callee : Typ) (produced result : Typ 2) : Trm :=
  callWith callee (Typ.arrow .TLit produced) result (λ make => .apply make (.pure (.val (.lit bFalse))))

def avoidCovariant : Trm := callComputed depCov m1 b1

def avoidContravariant : Trm := callComputed depContra m1 Typ.idFn

def avoidInvariant : Trm := callComputed depInv m1 m1

def avoidInvertedMember : Trm := callComputed depContraInv m1 (Typ.arrow .TBot .TLit)

def avoidCorrelated : Trm := callComputed depSelf m1 (Typ.arrow .TLit b1)

def avoidIntersected : Trm := callComputed depSelf mAnd wideMeetResult

def avoidUnion : Trm := callComputed depSelf mOr (Typ.arrow aAnd (.TOr b1 b2))

def strictBottom : Trm := callComputed Typ.idFn .TBot .TBot

def pureReference : Trm := callWith depCov m1 selected

private def selectMember (member : Typ) (lower : Typ 1) (upper : Typ 2) : Trm :=
  curried member lower upper (λ _ value => .apply capturedIdentity.2 (.pure (.ref value .same)))

def selectAnd : Trm := selectMember mAnd aOr (.TAnd b1 b2)

def selectOr : Trm := selectMember mOr aAnd (.TOr b1 b2)

private def composeMember (member : Typ) (upper : Typ 3) : Trm :=
  curried member (.TOnlyMember .TBot selected) (Typ.arrow selected upper)
    (λ _ _ => lambda selected upper (λ value => .pure (.ref value .same)))

def composeAnd : Trm := composeMember mAnd (.TAnd b1 b2)

def composeOr : Trm := composeMember mOr (.TOr b1 b2)

def badParam : Trm := identityFn badMember

def badTypeDef {serial} : Trm serial := .pure (.val (.onlyTypeDef badMember))

def badUnionParam : Trm := identityFn (.TOr badMember .TLit)

def conflictingCall : Trm := callWith conflictingFns .TLit badMember

def bottomBadBounds : Trm := lambda .TBot (.TOnlyMember badMember badMember) (λ _ => badTypeDef)

def meetBadBounds : Trm := lambda mAnd (.TOnlyMember badMember badMember) (λ _ => badTypeDef)

def badMemberNarrowing : Trm :=
  curried nestedBoolType dependentOverload .TLit (λ _ f => .apply (.pure (.ref f .same)) (.pure (.val (.lit bFalse))))

namespace Malformed

def applyAndToUnion : Trm := callWith fnAnd aOr (.TAnd b1 b2)

def applyOrToLeft : Trm := callWith fnOr .TLit (.TOr b1 b2)

def inhabitBadParam : Trm := .apply badParam InDSub.boolType

def bottomUnboundRef : Trm := lambda .TBot .TBot (λ _ => .pure (outerRef .only))

def bottomIllTypedApp : Trm :=
  lambda .TBot .TLit (λ _ => .apply (.pure (.val (.lit bFalse))) (.pure (.val (.lit bTrue))))

end Malformed

end InSysDDiamond

end Trm

end Tests.SysDDiamond.Sanity
