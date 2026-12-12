import «Tests».SysDDiamond.ValDemo

namespace Tests.SysDDiamond.Sanity

open Lp2lc.Active.SysDDiamond

namespace Typ

variable {n}

def arrow (input : Typ n) (output : Typ (n + 1)) : Typ n :=
  .TFn input (.mk (λ _ => output))

def tFalse : Typ := .TLit

def idFn : Typ n := arrow .TLit .TLit

def get1st : Typ n := arrow .TLit idFn

def apply1stOn2ndFn : Typ n := arrow idFn idFn

namespace InDSub

def boolType : Typ n := .TOnlyMember .TLit .TLit

def fnType : Typ n := .TOnlyMember idFn idFn

def boundedMember : Typ n := .TOnlyMember .TBot .TLit

def lowerBoundedMember : Typ n := .TOnlyMember .TLit .TTop

def abstractMember : Typ n := .TOnlyMember .TBot .TTop

def dependentId : Typ n :=
  .TFn abstractMember (.mk (λ x =>
    .TFn (.TOnlySelection (.ref x .same)) (.mk (λ _ => .TOnlySelection (.ref x (.lower .same))))))

def dependentType : Typ n :=
  .TFn abstractMember (.mk (λ x =>
    let selected := .TOnlySelection (.ref x .same)
    .TOnlyMember selected selected))

def capturedId : Typ n :=
  .TFn abstractMember (.mk (λ x =>
    arrow abstractMember
      (.TFn (.TOnlySelection (.ref x (.lower .same))) (.mk (λ _ =>
        .TOnlySelection (.ref x (.lower (.lower .same))))))))

def boundedDependentId : Typ n :=
  .TFn boundedMember (.mk (λ x => arrow (.TOnlySelection (.ref x .same)) .TLit))

def selectedBool : Typ n := .TOnlySelection (.val (.onlyTypeDef .TLit))

def selectedFn : Typ n := .TOnlySelection (.val (.onlyTypeDef idFn))

end InDSub

namespace InSysDDiamond

def aAnd : Typ n := .TAnd .TLit idFn

def aOr : Typ n := .TOr .TLit idFn

def b1 : Typ n := .TOr aOr InDSub.boolType

def b2 : Typ n := .TOr aOr get1st

def m1 : Typ n := .TOnlyMember .TLit b1

def m2 : Typ n := .TOnlyMember idFn b2

def mAnd : Typ n := .TAnd m1 m2

def mOr : Typ n := .TOr m1 m2

def mergedAnd : Typ n := .TOnlyMember aOr (.TAnd b1 b2)

def mergedOr : Typ n := .TOnlyMember aAnd (.TOr b1 b2)

def f1 : Typ n := arrow .TLit b1

def f2 : Typ n := arrow idFn b2

def fnAnd : Typ n := .TAnd f1 f2

def fnOr : Typ n := .TOr f1 f2

def wideMeetResult : Typ n := arrow aOr (.TAnd b1 b2)

def wideJoinResult : Typ n := arrow aOr (.TOr b1 b2)

private def selectResult (input : Typ n) : Typ n :=
  .TFn input (.mk (λ x => .TOnlySelection (.ref x .same)))

def depCov : Typ n := selectResult m1

def memberFns : Typ n := .TAnd (arrow m1 b1) (arrow m2 b2)

def depAnd : Typ n := .TAnd depCov (arrow m2 b2)

def depOr : Typ n := .TOr depCov (arrow m2 b2)

def depWide : Typ n := selectResult mOr

def depContra : Typ n :=
  .TFn m1 (.mk (λ x => arrow (.TOnlySelection (.ref x .same)) .TLit))

def depInv : Typ n :=
  .TFn m1 (.mk (λ x =>
    let selected := .TOnlySelection (.ref x .same)
    .TOnlyMember selected selected))

def depContraInv : Typ n :=
  .TFn m1 (.mk (λ x =>
    let selected := .TOnlySelection (.ref x .same)
    arrow (.TOnlyMember selected selected) .TLit))

def depSelf : Typ n := InDSub.dependentId

def badMember : Typ n := .TAnd InDSub.boolType InDSub.fnType

def conflictingFns : Typ n := .TAnd (arrow .TLit InDSub.boolType) (arrow .TLit InDSub.fnType)

def nestedBoolType : Typ n := .TAnd InDSub.boolType (.TOnlyMember InDSub.boolType InDSub.boolType)

def dependentOverload : Typ n := .TAnd (arrow .TTop .TLit) (selectResult InDSub.boolType)

def badBound : Typ n := .TOnlyMember InDSub.boolType InDSub.fnType

def depBadUpper : Typ n := arrow badBound (arrow InDSub.fnType .TLit)

def depBadMid : Typ n := .TFn badBound (.mk (λ x => arrow (.TOnlySelection (.ref x .same)) .TLit))

def depBadLower : Typ n := arrow badBound (arrow InDSub.boolType .TLit)

end InSysDDiamond

end Typ

end Tests.SysDDiamond.Sanity
