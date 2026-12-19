import «Tests».SysDDiamond.ValDemo

namespace Tests.SysDDiamond.Sanity

open Lp2lc.Active.SysDDiamond

namespace Typ

def tFalse : Typ := .TLit

section
variable {serial}

def arrow (input : Typ serial) (output : Typ (serial + 1)) : Typ serial :=
  .TFn input (.mk (λ _ => output))

def idFn : Typ serial := arrow .TLit .TLit

def get1st : Typ serial := arrow .TLit idFn

def apply1stOn2ndFn : Typ serial := arrow idFn idFn

namespace InDSub

def boolType : Typ serial := .TOnlyMember .TLit .TLit

def fnType : Typ serial := .TOnlyMember idFn idFn

def boundedMember : Typ serial := .TOnlyMember .TBot .TLit

def lowerBoundedMember : Typ serial := .TOnlyMember .TLit .TTop

def abstractMember : Typ serial := .TOnlyMember .TBot .TTop

def dependentId : Typ serial :=
  .TFn abstractMember (.mk (λ x =>
    .TFn (.TOnlySelection (.ref x .same)) (.mk (λ _ => .TOnlySelection (.ref x (.lower .same))))))

def dependentType : Typ serial :=
  .TFn abstractMember (.mk (λ x =>
    let selected := .TOnlySelection (.ref x .same)
    .TOnlyMember selected selected))

def capturedId : Typ serial :=
  .TFn abstractMember (.mk (λ x =>
    arrow abstractMember
      (.TFn (.TOnlySelection (.ref x (.lower .same))) (.mk (λ _ =>
        .TOnlySelection (.ref x (.lower (.lower .same))))))))

def boundedDependentId : Typ serial :=
  .TFn boundedMember (.mk (λ x => arrow (.TOnlySelection (.ref x .same)) .TLit))

def selectedBool : Typ serial := .TOnlySelection (.val (.onlyTypeDef .TLit))

def selectedFn : Typ serial := .TOnlySelection (.val (.onlyTypeDef idFn))

end InDSub

namespace InSysDDiamond

def aAnd : Typ serial := .TAnd .TLit idFn

def aOr : Typ serial := .TOr .TLit idFn

def b1 : Typ serial := .TOr aOr InDSub.boolType

def b2 : Typ serial := .TOr aOr get1st

def m1 : Typ serial := .TOnlyMember .TLit b1

def m2 : Typ serial := .TOnlyMember idFn b2

def mAnd : Typ serial := .TAnd m1 m2

def mOr : Typ serial := .TOr m1 m2

def mergedAnd : Typ serial := .TOnlyMember aOr (.TAnd b1 b2)

def mergedOr : Typ serial := .TOnlyMember aAnd (.TOr b1 b2)

def f1 : Typ serial := arrow .TLit b1

def f2 : Typ serial := arrow idFn b2

def fnAnd : Typ serial := .TAnd f1 f2

def fnOr : Typ serial := .TOr f1 f2

def wideMeetResult : Typ serial := arrow aOr (.TAnd b1 b2)

def wideJoinResult : Typ serial := arrow aOr (.TOr b1 b2)

private def selectResult (input : Typ serial) : Typ serial :=
  .TFn input (.mk (λ x => .TOnlySelection (.ref x .same)))

def depCov : Typ serial := selectResult m1

def memberFns : Typ serial := .TAnd (arrow m1 b1) (arrow m2 b2)

def depAnd : Typ serial := .TAnd depCov (arrow m2 b2)

def depOr : Typ serial := .TOr depCov (arrow m2 b2)

def depWide : Typ serial := selectResult mOr

def depContra : Typ serial :=
  .TFn m1 (.mk (λ x => arrow (.TOnlySelection (.ref x .same)) .TLit))

def depInv : Typ serial :=
  .TFn m1 (.mk (λ x =>
    let selected := .TOnlySelection (.ref x .same)
    .TOnlyMember selected selected))

def depContraInv : Typ serial :=
  .TFn m1 (.mk (λ x =>
    let selected := .TOnlySelection (.ref x .same)
    arrow (.TOnlyMember selected selected) .TLit))

def depSelf : Typ serial := InDSub.dependentId

def badMember : Typ serial := .TAnd InDSub.boolType InDSub.fnType

def conflictingFns : Typ serial := .TAnd (arrow .TLit InDSub.boolType) (arrow .TLit InDSub.fnType)

def nestedBoolType : Typ serial := .TAnd InDSub.boolType (.TOnlyMember InDSub.boolType InDSub.boolType)

def dependentOverload : Typ serial := .TAnd (arrow .TTop .TLit) (selectResult InDSub.boolType)

end InSysDDiamond

end

end Typ

end Tests.SysDDiamond.Sanity
