import «Lp2lc».Active.SysDDiamond.Serial.Infer
import «Lp2lc».Active.SysDDiamond.Hash
import «Tests».SysDDiamond.TrmDemo

namespace Tests.SysDDiamond.Sanity

open Lp2lc.Active.SysDDiamond Lp2lc.Active.Util
open Lean (toJson)

private def fuel := 24

private def infers (term : Trm) (expected : Typ) : Bool :=
  match term.infer .empty fuel with
  | .yield (some ⟨0, typ, .empty⟩) => astBEq typ expected toJson toJson
  | _ => false

private def rejects (term : Trm) : Bool :=
  match term.infer .empty fuel with
  | .yield none => true
  | _ => false

private def subtypeIs (left right : Typ) (expected : Bool := true) : Bool :=
  let source : CompilerTyp := ⟨0, left, .empty⟩
  match source.subtype ⟨0, right, .empty⟩ .empty fuel with
  | .yield accepted => accepted == expected
  | .outOfFuel => false

open Typ (arrow)

section baselineInference

open Trm

#guard [vFalse.asTrm, vTrue.asTrm, primitiveIdFnOnFalse, get1stOnTuple, get2ndOnTuple, primitiveTrueFnOnFalse,
  higherOrderApplication, primitiveLiteralIdFnOnFalse, primitiveFirstFnOnTuple].all (λ term => infers term .TLit)

#guard [primitiveIdFn, primitiveTrueFn, get1stOnFalse, primitiveLiteralIdFn].all (λ term => infers term Typ.idFn)

#guard [get1st, get2nd].all (λ term => infers term Typ.get1st)

#guard infers higherOrderId Typ.apply1stOn2ndFn

#guard [Malformed.WrongTIn, Malformed.ContainWrongTIn, Malformed.applyLit1, Malformed.applyLit2,
  Malformed.applyLitToApplication, Malformed.wrongNestedTIn, Malformed.primitiveLiteralIdFnOnFn].all rejects

open Trm.InDSub

#guard [(boolType, Typ.InDSub.boolType), (fnType, Typ.InDSub.fnType),
  (boundedId, arrow Typ.InDSub.boundedMember Typ.InDSub.boundedMember),
  (boundedApplication, Typ.InDSub.boundedMember), (selectedId, Typ.idFn), (selectedApplication, .TLit),
  (selectedFnId, Typ.apply1stOn2ndFn), (selectedFnApplication, .TLit),
  (dependentId, Typ.InDSub.dependentId), (dependentApplication, .TLit), (dependentType, Typ.InDSub.dependentType),
  (dependentTypeApplication, Typ.InDSub.boolType), (dependentFnTypeApplication, Typ.InDSub.fnType),
  (capturedId, Typ.InDSub.capturedId), (capturedApplication, .TLit), (capturedFnApplication, Typ.idFn),
  (boundedDependentId, Typ.InDSub.boundedDependentId), (boundedDependentApplication, .TLit)].all
    (λ (term, expected) => infers term expected)

#guard [Malformed.applyTypeDef, Malformed.wrongMember, Malformed.wrongSelectedArgument,
  Malformed.wrongSelectedFnArgument, Malformed.wrongDependentArgument].all rejects

end baselineInference

section baselineSubtyping

open Typ.InDSub

#guard [(.TBot, .TLit), (.TLit, .TTop), (arrow .TTop .TLit, Typ.idFn),
  (Typ.idFn, arrow .TLit .TTop), (boolType, boundedMember), (boolType, lowerBoundedMember),
  (fnType, abstractMember), (selectedBool, .TLit), (selectedFn, Typ.idFn)].all
    (λ (left, right) => subtypeIs left right)

#guard [(.TTop, .TLit), (.TLit, .TBot), (Typ.idFn, arrow .TTop .TLit), (Typ.idFn, .TLit),
  (boundedMember, boolType), (lowerBoundedMember, boolType), (fnType, boolType)].all
    (λ (left, right) => subtypeIs left right false)

end baselineSubtyping

open Typ.InSysDDiamond

section latticeSubtyping

#guard
  let a : Typ := .TLit
  let b := Typ.idFn
  let c := Typ.InDSub.boolType
  [(aAnd, .TAnd b a), (aOr, .TOr b a), (.TAnd a a, a), (.TOr a a, a),
    (.TAnd a .TTop, a), (.TOr a .TBot, a), (.TAnd a .TBot, .TBot), (.TOr a .TTop, .TTop),
    (.TAnd aOr c, .TOr (.TAnd a c) (.TAnd b c)), (.TOr aAnd c, .TAnd (.TOr a c) (.TOr b c)),
    (mAnd, mergedAnd)].all (λ (left, right) => subtypeIs left right && subtypeIs right left)

#guard subtypeIs mOr mergedOr

#guard [(aOr, aAnd), (aOr, .TLit), (.TLit, aAnd), (aAnd, .TBot), (mergedOr, mOr)].all
  (λ (left, right) => subtypeIs left right false)

end latticeSubtyping

section functionSubtyping

-- The intersection is a strict supertype of both the widened-domain and dependent functions.
#guard [(wideMeetResult, fnAnd), (depWide, memberFns)].all (λ (left, right) => subtypeIs left right)

#guard [(fnAnd, wideMeetResult), (fnAnd, wideJoinResult), (memberFns, depWide)].all
  (λ (left, right) => subtypeIs left right false)

end functionSubtyping

open Trm.InSysDDiamond

section functionApplication

#guard [(applyAndLeft, arrow fnAnd (arrow .TLit b1)), (applyAndRight, arrow fnAnd (arrow Typ.idFn b2)),
  (applyAndBoth, arrow fnAnd (arrow aAnd (.TAnd b1 b2))),
  (applyOrBoth, arrow fnOr (arrow aAnd (.TOr b1 b2)))].all (λ (term, expected) => infers term expected)

-- Both dependent applications retain the argument's lexical selection after instantiation.
#guard [(applyDepAnd, depAnd, Pre.AST.TAnd), (applyDepOr, depOr, Pre.AST.TOr)].all
  (λ (term, callee, combine) => infers term
    (arrow callee (.TFn mAnd (.mk (λ a => combine (.TOnlySelection (.ref a .same)) b2)))))

#guard [Malformed.applyAndToUnion, Malformed.applyOrToLeft].all rejects

end functionApplication

section badBounds

#guard [Malformed.badParam, Malformed.badTypeDef, Malformed.badUnionParam, Malformed.conflictingCall,
  Malformed.bottomBadBounds, Malformed.meetBadBounds, Malformed.bottomUnboundRef, Malformed.bottomIllTypedApp].all rejects

#guard infers bottomMeet (arrow (.TAnd .TBot m1) (.TAnd .TBot m1))

end badBounds

section avoidance

#guard
  let computed (callee : Typ 0) (produced : Typ 2) (result : Typ 2) :=
    arrow callee (arrow (arrow .TLit produced) result)
  [(avoidCovariant, computed depCov m1 b1), (avoidContravariant, computed depContra m1 Typ.idFn),
    (avoidInvariant, computed depInv m1 m1), (avoidInvertedMember, computed depContraInv m1 (arrow .TBot .TLit)),
    (avoidCorrelated, computed depSelf m1 (arrow .TLit b1)),
    (avoidIntersected, computed depSelf mAnd (arrow aOr (.TAnd b1 b2))),
    (avoidUnion, computed depSelf mOr (arrow aAnd (.TOr b1 b2))),
    (strictBottom, computed Typ.idFn .TBot .TBot)].all (λ (term, expected) => infers term expected)

#guard infers pureReference (arrow depCov depCov)

end avoidance

section composition

#guard
  let composed (member : Typ 0) (upper : Typ 3) :=
    .TFn member (.mk (λ x =>
      .TFn (.TOnlyMember .TBot (.TOnlySelection (.ref x .same))) (.mk (λ y =>
        arrow (.TOnlySelection (.ref y .same)) upper))))
  [(selectAnd, arrow mAnd (arrow aOr (.TAnd b1 b2))), (selectOr, arrow mOr (arrow aAnd (.TOr b1 b2))),
    (composeAnd, composed mAnd (.TAnd b1 b2)), (composeOr, composed mOr (.TOr b1 b2))].all
      (λ (term, expected) => infers term expected)

end composition

end Tests.SysDDiamond.Sanity
