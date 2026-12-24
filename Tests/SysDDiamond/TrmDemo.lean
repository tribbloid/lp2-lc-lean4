import «Lp2lc».Active.SysDDiamond.Hash
import «Lp2lc».Active.SysDDiamond.Soundness.Eval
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

section singleton

private def singleton : Typ 1 := .TSingleton (.ref IndexEncoding.SerialProxy.only .same)

def keep : Trm := lambda .TTop singleton (λ x => .pure (.ref x .same))

def use : Trm :=
  curried Typ.idFn singleton Typ.idFn (λ _ g =>
    lambda .TLit .TLit (λ b => .apply (.pure (outerRef g)) (.pure (.ref b .same))))

def useKept : Trm := .apply (.apply (.apply use primitiveIdFn) (.apply keep primitiveIdFn)) vTrue.asTrm

-- Slot one names x in keep and f in use. Each singleton must retain its own preceding context.
#guard Id.run do
  let recover (domain : Typ) (annotation : Typ 1) : Option Typ := do
    let ctx : CompilerCtx := NatBindings.empty.extend domain
    let ⟨1, .TSingleton (.ref _ under), captured⟩ ← ctx.extend annotation 2 | none
    let ⟨0, original, .empty⟩ ← captured under.sourceIndex.down | none
    return original
  let .pure (.val (.fn input output _)) := keep | return false
  let .pure (.val (.fn callee _ body)) := use | return false
  let .pure (.val (.fn alias _ _)) := body.apply .only | return false
  let some .TTop := recover input (output.apply .only) | return false
  let some (.TFn .TLit _) := recover callee alias | return false
  return !astBEq alias (selected : Typ 1) Lean.toJson Lean.toJson

#guard match useKept.evaluate .empty 4 with
  | .yield (some ⟨_, .lit repr, _⟩) => repr == bTrue
  | _ => false

end singleton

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
