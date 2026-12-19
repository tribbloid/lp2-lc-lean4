import «Lp2lc».Active.DTLC.Hash
import «Tests».DTLC.ValDemo

namespace Tests.DTLC.Sanity

open Lp2lc.Active.DTLC Lp2lc.Active.Util
open Lean (toJson)

deriving instance BEq for Return

abbrev shouldYieldSyntax (computation : RecOpt (Return ExeVal)) (fuel : Nat) (expected : Return Val) : Prop :=
  let offset (n index : Nat) := toJson (Int.ofNat index - Int.ofNat n)
  letI : BEq ExeVal := ⟨λ actual expected =>
    astBEq actual.value expected.value (offset actual.serial) toJson (offset expected.serial)⟩
  computation.shouldYield fuel (expected.map (λ value => ⟨0, value, .empty⟩))

namespace Trm

def primitiveIdFn : Trm :=
  .pure (.val Val.idFn)

def primitiveIdFnOnFalse : Trm :=
  .apply primitiveIdFn vFalse

def get1st : Trm :=
  .pure (.val
    (.fn .TLit
      (.mk (λ first =>
        .pure (.val (.fn .TLit (.mk (λ _ => .pure (.ref first (.lower .same))))))))))

def get2nd : Trm :=
  .pure (.val
    (.fn .TLit
      (.mk (λ _ =>
        .pure (.val (.fn .TLit (.mk (λ second => .pure (.ref second .same)))))))))

def get1stOnTuple : Trm :=
  .apply (.apply get1st vFalse) vTrue

def get2ndOnTuple : Trm :=
  .apply (.apply get2nd vFalse) vTrue

def primitiveTrueFn : Trm :=
  .pure (.val (.fn .TLit (.mk (λ _ => .pure (.val (.lit bTrue))))))

def primitiveTrueFnOnFalse : Trm :=
  .apply primitiveTrueFn vFalse

def get1stOnFalse : Trm :=
  .apply get1st vFalse

def higherOrderId : Trm :=
  .pure (.val (.fn (.TFn .TLit (.mk (λ _ => .TLit))) (.mk (λ fn => .pure (.ref fn .same)))))

def higherOrderApplication : Trm :=
  .apply (.apply higherOrderId primitiveIdFn) vFalse

def primitiveLiteralIdFn : Trm :=
  .pure (.val (.fnPrimitive (.mk (λ _ => .TLit)) .lit))

def primitiveLiteralIdFnOnFalse : Trm :=
  .apply primitiveLiteralIdFn vFalse

def primitiveFirstFnOnTuple : Trm :=
  .apply
    (.apply (.pure (.val (.fnPrimitive (.mk (λ _ => (.TFn .TLit (.mk (λ _ => .TLit)))))
      (λ first => .fnPrimitive (.mk (λ _ => .TLit)) (λ _ => .lit first))))) vFalse) vTrue

namespace Malformed

def WrongTIn : Trm :=
  .apply primitiveIdFn primitiveIdFn

def ContainWrongTIn : Trm :=
  .apply WrongTIn vFalse

def applyLit1 : Trm :=
  .apply vFalse vTrue

def applyLit2 : Trm :=
  .apply (.apply primitiveIdFn vFalse) vTrue

def applyLitToApplication : Trm :=
  .apply vFalse primitiveIdFnOnFalse

def wrongNestedTIn : Trm :=
  .apply higherOrderId get1st

def primitiveLiteralIdFnOnFn : Trm :=
  .apply primitiveLiteralIdFn primitiveIdFn

end Malformed

namespace Corrupted

def corruptApplication (n : Nat := 0) : Trm n :=
  .apply (.pure (.val (.fnPrimitive (.mk (λ _ => (.TFn .TLit (.mk (λ _ => .TLit))))) .lit))) (.pure (.val (.lit bFalse)))

def corruptedCallee : Trm :=
  .apply corruptApplication vTrue

def corruptedArgument : Trm :=
  .apply higherOrderId corruptApplication

def corruptedBody : Trm :=
  .apply (.pure (.val (.fn .TLit (.mk (λ _ => corruptApplication 1))))) vFalse

def illTypedPrimitiveResult : Trm :=
  .apply (.pure (.val (.fnPrimitive (.mk (λ _ => .TLit))
    (λ _ => .fn .TLit (.mk (λ _ => .apply (.pure (.val (.lit "bad"))) (.pure (.val (.lit "bad"))))))))) vFalse

def primitiveFnOnTuple : Trm :=
  .apply
    (.apply (.pure (.val (.fnPrimitive (.mk (λ _ => (.TFn .TLit (.mk (λ _ => .TLit)))))
      (λ _ => .fnPrimitive (.mk (λ _ => .TLit)) (λ _ => Val.idFn))))) vFalse) vTrue

end Corrupted

end Trm

end Tests.DTLC.Sanity
