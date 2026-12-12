import «Tests».SysDDiamond.TypDemo

namespace Tests.SysDDiamond.Sanity

open Lp2lc.Active.SysDDiamond Lp2lc.Active.Util

namespace Trm

variable {n}

private def lambda (input : Typ n) (body : (x : IndexEncoding.SerialProxy (n + 1)) → Trm (n + 1)) : Trm n :=
  .pure (.val (.fn input (.mk body)))

private def outerRef (x : IndexEncoding.SerialProxy n) : Lp2lc.Active.SysDDiamond.Pure (n + 1) :=
  .ref (P' := { B := String, I := .Serial, index := ⟨n⟩ }) x (.lower .same)

private def identityFn (input : Typ n) : Trm n :=
  lambda input (λ x => .pure (.ref x .same))

/-- Encode a result annotation with an identity function at the annotated type. -/
private def ascribed (term : Trm n) (typ : Typ n) : Trm n :=
  .apply (identityFn typ) term

def primitiveIdFn : Trm := Val.idFn.asTrm

def primitiveIdFnOnFalse : Trm := .apply primitiveIdFn vFalse.asTrm

def get1st : Trm :=
  lambda .TLit (λ first => lambda .TLit (λ _ => .pure (outerRef first)))

def get2nd : Trm := lambda .TLit (λ _ => identityFn .TLit)

def get1stOnFalse : Trm := .apply get1st vFalse.asTrm

def get1stOnTuple : Trm := .apply get1stOnFalse vTrue.asTrm

def get2ndOnTuple : Trm := .apply (.apply get2nd vFalse.asTrm) vTrue.asTrm

def primitiveTrueFn : Trm := lambda .TLit (λ _ => .pure (.val (.lit bTrue)))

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
  lambda Typ.InDSub.abstractMember (λ x => identityFn (.TOnlySelection (.ref x .same)))

def dependentApplication : Trm := .apply (.apply dependentId boolType) vFalse.asTrm

def dependentType : Trm :=
  lambda Typ.InDSub.abstractMember (λ x => .pure (.val (.onlyTypeDef (.TOnlySelection (.ref x .same)))))

def dependentTypeApplication : Trm := .apply dependentType boolType

def dependentFnTypeApplication : Trm := .apply dependentType fnType

def capturedId : Trm :=
  lambda Typ.InDSub.abstractMember (λ x =>
    lambda Typ.InDSub.abstractMember (λ _ => identityFn (.TOnlySelection (outerRef x))))

def capturedApplication : Trm := .apply (.apply (.apply capturedId boolType) fnType) vFalse.asTrm

def capturedFnApplication : Trm := .apply (.apply (.apply capturedId fnType) boolType) primitiveIdFn

def boundedDependentId : Trm :=
  lambda Typ.InDSub.boundedMember (λ x =>
    lambda (.TOnlySelection (.ref x .same)) (λ value => ascribed (.pure (.ref value .same)) .TLit))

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

private def callWith (callee : Typ) (parameter : Typ 1) (argument : (arg : Trm 2) → Trm 2 := id) : Trm :=
  lambda callee (λ f =>
    lambda parameter (λ x => .apply (.pure (outerRef f)) (argument (.pure (.ref x .same)))))

def applyAndLeft : Trm := callWith fnAnd .TLit

def applyAndRight : Trm := callWith fnAnd Typ.idFn

def applyAndBoth : Trm := callWith fnAnd aAnd

def applyOrBoth : Trm := callWith fnOr aAnd

def applyDepAnd : Trm := callWith depAnd mAnd

def applyDepOr : Trm := callWith depOr mAnd

def bottomMeet : Trm := identityFn (.TAnd .TBot m1)

private def callComputed (callee : Typ) (produced : Typ 2) : Trm :=
  callWith callee (Typ.arrow .TLit produced) (λ make => .apply make (.pure (.val (.lit bFalse))))

def avoidCovariant : Trm := callComputed depCov m1

def avoidContravariant : Trm := callComputed depContra m1

def avoidInvariant : Trm := callComputed depInv m1

def avoidInvertedMember : Trm := callComputed depContraInv m1

def avoidCorrelated : Trm := callComputed depSelf m1

def avoidIntersected : Trm := callComputed depSelf mAnd

def avoidUnion : Trm := callComputed depSelf mOr

def strictBottom : Trm := callComputed Typ.idFn .TBot

def pureReference : Trm := callWith depCov m1

private def selectMember (member : Typ) (lower : Typ 1) (upper : Typ 2) : Trm :=
  lambda member (λ x =>
    lambda lower (λ value =>
      ascribed (.apply (identityFn (.TOnlySelection (outerRef x))) (.pure (.ref value .same))) upper))

def selectAnd : Trm := selectMember mAnd aOr (.TAnd b1 b2)

def selectOr : Trm := selectMember mOr aAnd (.TOr b1 b2)

private def composeMember (member : Typ) (upper : Typ 3) : Trm :=
  lambda member (λ x =>
    lambda (.TOnlyMember .TBot (.TOnlySelection (.ref x .same))) (λ y =>
      lambda (.TOnlySelection (.ref y .same)) (λ value => ascribed (.pure (.ref value .same)) upper)))

def composeAnd : Trm := composeMember mAnd (.TAnd b1 b2)

def composeOr : Trm := composeMember mOr (.TOr b1 b2)

def badParam : Trm := identityFn badMember

def badTypeDef : Trm n := .pure (.val (.onlyTypeDef badMember))

def badUnionParam : Trm := identityFn (.TOr badMember .TLit)

def conflictingCall : Trm := callWith conflictingFns .TLit

def bottomBadBounds : Trm := lambda .TBot (λ _ => badTypeDef)

def meetBadBounds : Trm := lambda mAnd (λ _ => badTypeDef)

def badMemberNarrowing : Trm :=
  lambda nestedBoolType (λ _ =>
    lambda dependentOverload (λ f => .apply (.pure (.ref f .same)) (.pure (.val (.lit bFalse)))))

def bottomIllTypedApp : Trm :=
  lambda .TBot (λ _ => .apply (.pure (.val (.lit bFalse))) (.pure (.val (.lit bTrue))))

def vacuousCall : Trm :=
  lambda badBound (λ _x =>
    lambda Typ.InDSub.boolType (λ y =>
      lambda (.TOnlySelection (.ref y .same)) (λ f =>
        .apply (.pure (.ref f .same)) (.pure (.val (.lit bFalse))))))

namespace Malformed

def applyAndToUnion : Trm := callWith fnAnd aOr

def applyOrToLeft : Trm := callWith fnOr .TLit

def inhabitBadParam : Trm := .apply badParam InDSub.boolType

def bottomUnboundRef : Trm := lambda .TBot (λ _ => .pure (outerRef .only))

end Malformed

end InSysDDiamond

end Trm

end Tests.SysDDiamond.Sanity
