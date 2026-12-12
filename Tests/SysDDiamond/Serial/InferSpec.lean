import «Lp2lc».Active.SysDDiamond.Serial.Infer
import «Lp2lc».Active.SysDDiamond.Hash
import «Tests».SysDDiamond.TrmDemo

namespace Tests.SysDDiamond.Sanity

open Lp2lc.Active.SysDDiamond Lp2lc.Active.Util
open Lean (toJson)

private def fuel := 24

private def infers (term : Trm) (expected : Typ) (bindings : CompilerBindings := .empty) : Bool :=
  match term.infer bindings fuel with
  | .yield (some ⟨0, typ, .empty⟩) => astBEq typ expected toJson toJson
  | _ => false

private def rejects (term : Trm) : Bool :=
  match term.infer .empty fuel with
  | .yield none => true
  | _ => false

private def uncaptured {n} (typ : Typ n) : CompilerTyp := ⟨n, typ, .empty⟩

private def compilerSubtypeIs (left right : CompilerTyp) (expected : Bool)
    (context : NatBindings CompilerTyp) (budget : Nat) : Bool :=
  match left.subtype right context budget with
  | .yield accepted => accepted == expected
  | .outOfFuel => false

private def subtypeIs (left right : Typ) (expected : Bool := true)
    (context : NatBindings CompilerTyp := .empty) (budget : Nat := fuel) : Bool :=
  compilerSubtypeIs (uncaptured left) (uncaptured right) expected context budget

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

#guard
  let alias {n} : Typ n := .TOnlyMember badMember badMember
  let badUnion {n} : Typ n := .TOr badMember .TLit
  let bottomMember {n} : Typ n := .TAnd .TBot m1
  [(badParam, arrow badMember badMember), (badTypeDef, alias), (badUnionParam, arrow badUnion badUnion),
    (conflictingCall, arrow conflictingFns (arrow .TLit badMember)), (bottomBadBounds, arrow .TBot alias),
    (meetBadBounds, arrow mAnd alias), (bottomMeet, arrow bottomMember bottomMember),
    (bottomIllTypedApp, arrow .TBot .TBot),
    (badMemberNarrowing, arrow nestedBoolType (arrow dependentOverload .TLit))].all
      (λ (term, expected) => infers term expected)

#guard [Malformed.inhabitBadParam, Malformed.bottomUnboundRef].all rejects

#guard subtypeIs Typ.InDSub.boolType badMember false

-- A bottom parameter supplies the bounds needed to compare dependent results.
#guard
  let a := arrow .TTop .TTop
  let b : Typ := .TFn .TBot (.mk (λ x => .TOnlySelection (.ref x .same)))
  let c := arrow .TBot .TLit
  [(a, b), (b, c), (a, c)].all (λ (left, right) => subtypeIs left right)

-- Inconsistent source intervals still participate in member subtyping.
#guard
  let m3 := Typ.InDSub.boundedMember
  let a := .TAnd m2 m3
  let b := .TAnd (.TOr m1 m2) m3
  let c := .TOnlyMember aAnd .TLit
  let inverted := .TOnlyMember .TTop .TBot
  [(a, b), (b, c), (a, c), (inverted, inverted)].all (λ (left, right) => subtypeIs left right)

-- Re-infer each closure by looking it up in a runtime binding.
#guard
  let x : IndexEncoding.SerialProxy 1 := .only
  let selected : Typ 1 := .TOnlySelection (.ref x .same)
  let annotation := .TAnd selected Typ.InDSub.boolType
  let narrowed {n} : Typ n := .TAnd Typ.InDSub.fnType Typ.InDSub.boolType
  let overload {n} : Typ n := .TAnd (arrow .TTop Typ.InDSub.boolType) (arrow .TLit Typ.InDSub.fnType)
  let badInhabited : Val 1 := .fn selected (.mk (λ _y =>
    .pure (.val (.fn .TLit (.mk (λ n =>
      .apply (.pure (.val (.fn Typ.idFn (.mk (λ value => .pure (.ref value .same))))))
        (.pure (.ref n .same))))))))
  let badClosure : Val 1 := .fn annotation (.mk (λ y => .pure (.ref y .same)))
  let badTypeDef : Val 1 := .onlyTypeDef annotation
  let badOverload : Val 1 := .fn overload (.mk (λ f =>
    .apply (.pure (.ref f .same)) (.pure (.ref x (.lower .same)))))
  let capturedFn : ExeVal := ⟨0, .onlyTypeDef Typ.InDSub.fnType, .empty⟩
  let cases : List (Val 1 × ExeVal × Typ) :=
    [(badInhabited, ⟨0, .onlyTypeDef .TBot, .empty⟩, arrow .TBot (arrow .TLit .TBot)),
      (badClosure, capturedFn, arrow narrowed narrowed), (badTypeDef, capturedFn, .TOnlyMember narrowed narrowed),
      (badOverload, ⟨0, .lit bFalse, .empty⟩, arrow overload badMember)]
  cases.all (λ (value, captured, expected) =>
    let bindings : ExeBindings := NatBindings.empty.set 0 ⟨1, value, NatBindings.empty.set 1 captured⟩
    infers (.pure (.ref IndexEncoding.SerialProxy.only .same)) expected bindings.asCompilerBindings)

end badBounds

section vacuousBounds

open Typ (idFn)
open Typ.InDSub (boolType fnType boundedMember abstractMember)

private def contextOf (typ : Typ) : NatBindings CompilerTyp := NatBindings.empty.set 1 (uncaptured typ)

private def ctxBad : NatBindings CompilerTyp := contextOf badBound

private def xType : Typ 1 := .TOnlySelection (.ref IndexEncoding.SerialProxy.only .same)

private def exactMember (typ : Typ) : Typ := .TOnlyMember typ typ

private def subtypesIn (context : NatBindings CompilerTyp) (pairs : List (Typ × Typ)) (expected : Bool := true) : Bool :=
  pairs.all (λ (left, right) => subtypeIs left right expected context)

private def subtypeChain {n} (context : NatBindings CompilerTyp) (lower middle upper : Typ n) : Bool :=
  [(lower, middle), (middle, upper), (lower, upper)].all
    (λ (left, right) => compilerSubtypeIs (uncaptured left) (uncaptured right) true context fuel)

private def literalAndFunctionEquivalent (context : NatBindings CompilerTyp) : Bool :=
  subtypesIn context [(.TLit, idFn), (idFn, .TLit)]

#guard infers vacuousCall
  (arrow badBound (.TFn boolType (.mk (λ y => arrow (.TOnlySelection (.ref y .same)) .TLit))))

-- Case0 composes the selection bounds. Case1 uses the same bounds in contravariant arrow inputs.
#guard subtypeChain ctxBad boolType xType fnType
#guard subtypeChain ctxBad (arrow fnType .TLit) (arrow xType .TLit) (arrow boolType .TLit)

-- Case2 introduces the vacuous bound inside a dependent function's result.
#guard [.empty, contextOf boolType].all (λ context =>
  subtypeChain context (depBadUpper : Typ) depBadMid depBadLower)

-- The result of the middle function selects the member of the inner parameter.
#guard
  let dependentResult (result : Binder 1 .typ) : Typ := arrow badBound (.TFn boolType result)
  let depA := dependentResult (.mk (λ _y => idFn))
  let depB := dependentResult (.mk (λ y => .TOnlySelection (.ref y .same)))
  let depC := dependentResult (.mk (λ _y => .TLit))
  subtypeChain .empty depA depB depC

-- Bad, Bad2, and Bad3 expose the same pair of bounds at depths 1, 2, and 3.
#guard
  let ctxBad2 := contextOf (.TOnlyMember (exactMember boolType) (exactMember fnType))
  let ctxBad3 := contextOf (.TOnlyMember (exactMember (exactMember boolType)) (exactMember (exactMember fnType)))
  [ctxBad, ctxBad2, ctxBad3].all (λ context =>
    literalAndFunctionEquivalent context && subtypeIs .TLit boolType false context)

-- Inversion exposes bottom in Bot2 and composes distinct bounds in either traversal order.
#guard
  let ctxBot2 := contextOf (.TOnlyMember fnType (exactMember .TBot))
  let fromLiteral := uncaptured (.TOnlyMember .TLit fnType : Typ)
  let toLiteral := uncaptured (.TOnlyMember boolType .TLit : Typ)
  let ctxChain := (NatBindings.empty.set 1 fromLiteral).set 2 toLiteral
  let ctxChainRev := (NatBindings.empty.set 2 toLiteral).set 1 fromLiteral
  [ctxChain, ctxChainRev].all (λ context =>
    subtypeIs boolType fnType (context := context) && literalAndFunctionEquivalent context) &&
  subtypeIs idFn .TBot (context := ctxBot2) &&
  [ctxBad, ctxBot2, ctxChain, ctxChainRev].all (λ context => subtypeIs .TLit .TBot false context)

-- Inversion must respect the lower member's own bounds.
#guard [badMember, .TOnlyMember .TTop .TBot].all (λ lower =>
  subtypesIn (contextOf (.TOnlyMember lower fnType)) [(.TLit, idFn), (.TTop, idFn), (idFn, .TBot)] false)

-- Structural subgoals still have access to the bound used by their enclosing comparison.
#guard subtypesIn ctxBad
  [(.TOnlyMember fnType boolType, badBound), (.TLit, arrow idFn .TLit), (arrow .TLit idFn, .TLit)]

-- Good bounds must reject within a small fuel budget.
#guard
  let withSelection (typ : Typ) := (contextOf typ).set 2 (uncaptured xType)
  let ctxGood2XY := withSelection (exactMember (exactMember boolType))
  let ctxStrictGood2XY := withSelection (.TOnlyMember boundedMember abstractMember)
  [ctxGood2XY, ctxStrictGood2XY].all (λ context => subtypeIs .TLit idFn false context (budget := 8))

end vacuousBounds

section avoidance

#guard
  let computed (callee : Typ) (produced : Typ 2) (result : Typ 2) :=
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
  let composed (member : Typ) (upper : Typ 3) :=
    .TFn member (.mk (λ x =>
      .TFn (.TOnlyMember .TBot (.TOnlySelection (.ref x .same))) (.mk (λ y =>
        arrow (.TOnlySelection (.ref y .same)) upper))))
  [(selectAnd, arrow mAnd (arrow aOr (.TAnd b1 b2))), (selectOr, arrow mOr (arrow aAnd (.TOr b1 b2))),
    (composeAnd, composed mAnd (.TAnd b1 b2)), (composeOr, composed mOr (.TOr b1 b2))].all
      (λ (term, expected) => infers term expected)

-- Composition retains the source and all bindings except the one it consumes.
#guard
  let a : Typ := .TLit
  let b := Typ.idFn
  let c := Typ.InDSub.boolType
  let d := Typ.InDSub.fnType
  let e := Typ.get1st
  let member (lower upper : Typ) : CompilerTyp := ⟨0, .TOnlyMember lower upper, .empty⟩
  let split := NatBindings.empty.set 1 (member a (.TOr c d))
  let ctxA := (split.set 2 (member (.TAnd a c) e)).set 3 (member (.TAnd a d) e)
  let ctxB1 := (NatBindings.empty.set 1 (member (.TAnd b d) c)).set 2 (member a b)
  let ctxB2 := (split.set 2 (member c e)).set 3 (member d e)
  [(a, e, ctxA), (.TAnd a d, c, ctxB1), (a, e, ctxB2)].all
    (λ (left, right, context) => subtypeIs left right (context := context))

end composition

end Tests.SysDDiamond.Sanity
