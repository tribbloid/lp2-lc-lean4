import «Lp2lc».Active.STLC.Serial.Eval
import «Tests».STLC.TrmDemo

namespace Lp2lc.Active.STLC.AST

open Lp2lc.Active.Util Tests.STLC.Sanity

variable {n} (trm : Trm n) (fuel : Nat)

/-- Check the returned value with fuel from `fuel` through 50. Invoke only as `trm.evalShouldYield fuel expected`. -/
private abbrev evalShouldYield (expected : Val) (bindings : ExeBindings := .empty) : Prop :=
  shouldYieldSyntax (trm.eval bindings) fuel (.some expected)

/-- Check runtime corruption for `reason` with fuel from `fuel` through 50.
Invoke as `trm.evalShouldCrash fuel reason`. -/
private abbrev evalShouldCrash (reason : Corruption)
    (bindings : ExeBindings := .empty) : Prop :=
  shouldYieldSyntax (trm.eval bindings) fuel (.corrupted reason)

private abbrev evalShouldFail (bindings : ExeBindings := .empty) : Prop :=
 (trm.eval bindings).shouldFail fuel

end Lp2lc.Active.STLC.AST

namespace Tests.STLC.Sanity.Trm

open Lp2lc.Active.Util Lp2lc.Active.STLC

section eval

#guard vFalse.asTrm.evalShouldYield 1 vFalse

#guard primitiveIdFn.evalShouldYield 1 Val.idFn

#guard primitiveIdFnOnFalse.evalShouldYield 2 vFalse

-- A nested identity is closed; a function returning its captured argument is not an identity.
#guard
  let trm : Trm := .apply get2nd vFalse
  trm.evalShouldYield 2 Val.idFn

#guard get1stOnTuple.evalShouldYield 3 vFalse

#guard get2ndOnTuple.evalShouldYield 3 vTrue

#guard primitiveTrueFnOnFalse.evalShouldYield 2 vTrue

#guard ¬ get1stOnFalse.evalShouldYield 2 Val.idFn

#guard higherOrderApplication.evalShouldYield 4 vFalse

#guard primitiveLiteralIdFnOnFalse.evalShouldYield 2 vFalse

#guard primitiveFirstFnOnTuple.evalShouldYield 3 vFalse

#guard Malformed.WrongTIn.evalShouldFail 3

#guard Malformed.ContainWrongTIn.evalShouldFail 4

#guard Malformed.applyLit1.evalShouldFail 2

#guard Malformed.applyLit2.evalShouldFail 3

#guard Malformed.applyLitToApplication.evalShouldFail 3

#guard Malformed.wrongNestedTIn.evalShouldFail 4

#guard Malformed.primitiveLiteralIdFnOnFn.evalShouldFail 2

#guard Corrupted.corruptApplication.evalShouldCrash 2 .malformedFnPrimitive

#guard Corrupted.corruptedCallee.evalShouldCrash 3 .malformedFnPrimitive

#guard Corrupted.corruptedArgument.evalShouldCrash 3 .malformedFnPrimitive

#guard Corrupted.corruptedBody.evalShouldCrash 3 .malformedFnPrimitive

#guard Corrupted.illTypedPrimitiveResult.evalShouldCrash 4 .malformedFnPrimitive

#guard Corrupted.primitiveFnOnTuple.evalShouldCrash 3 .malformedFnPrimitive

end eval

end Tests.STLC.Sanity.Trm
