import «Tests».DSub.ValDemo

namespace Tests.DSub.Sanity
open Lp2lc.Active.DSub

namespace Typ

def tFalse : AST 0 .typ :=
  .TLit

def idFn {n : Nat} : AST n .typ :=
  .TFn .TLit (.mk (λ _ => .TLit))

def get1st : AST 0 .typ :=
  .TFn .TLit (.mk (λ _ => (.TFn .TLit (.mk (λ _ => .TLit)))))

def apply1stOn2ndFn : AST 0 .typ :=
  .TFn (.TFn .TLit (.mk (λ _ => .TLit))) (.mk (λ _ => (.TFn .TLit (.mk (λ _ => .TLit)))))

namespace InDSub

variable {n : Nat}

def boolType : Typ n :=
  .TOnlyMember .TLit .TLit

def fnType : Typ n :=
  .TOnlyMember idFn idFn

def boundedMember : Typ n :=
  .TOnlyMember .TBot .TLit

def lowerBoundedMember : Typ n :=
  .TOnlyMember .TLit .TTop

def abstractMember : Typ n :=
  .TOnlyMember .TBot .TTop

def dependentId : Typ n :=
  .TFn abstractMember (.mk (λ x =>
    .TFn (.TOnlySelection (.ref x .same)) (.mk (λ _ => .TOnlySelection (.ref x (.lower .same))))))

def dependentType : Typ n :=
  .TFn abstractMember (.mk (λ x =>
    let selected := .TOnlySelection (.ref x .same)
    .TOnlyMember selected selected))

def capturedId : Typ n :=
  .TFn abstractMember (.mk (λ x =>
    .TFn abstractMember (.mk (λ _ =>
      .TFn (.TOnlySelection (.ref x (.lower .same))) (.mk (λ _ =>
        .TOnlySelection (.ref x (.lower (.lower .same)))))))))

def boundedDependentId : Typ n :=
  .TFn boundedMember (.mk (λ x =>
    .TFn (.TOnlySelection (.ref x .same)) (.mk (λ _ => .TLit))))

def selectedBool : Typ n :=
  .TOnlySelection (.val (.onlyTypeDef .TLit))

def selectedFn : Typ n :=
  .TOnlySelection (.val (.onlyTypeDef idFn))

end InDSub

end Typ

end Sanity
