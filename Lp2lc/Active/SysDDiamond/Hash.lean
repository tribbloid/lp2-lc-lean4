import Lean.Data.Json
import «Lp2lc».Active.SysDDiamond.Serial.Def

/-!
Runtime syntax signatures for tests. Primitive callbacks are opaque and represented by their declared result type.
-/

namespace Lp2lc.Active.SysDDiamond

open Lean (Json)

private def visit {P l} (self : Pre.AST P l) (get : ∀ index, P.I.getRefType index)
    (sig : P.I.Index ⊕ P.B → Json) : Json :=
  match self with
  | .TTop => "top"
  | .TBot => "bottom"
  | .TLit => "primitive"
  | .TAnd left right => .arr #["and", visit left get sig, visit right get sig]
  | .TOr left right => .arr #["or", visit left get sig, visit right get sig]
  | .TFn input (.mk output) => .arr #["fn", visit input get sig, visit (output (get P.Next.index)) get sig]
  | .lit repr => .arr #["lit", sig (.inr repr)]
  | .fn input (.mk output) (.mk body) =>
    let x := get P.Next.index
    .arr #["lam", visit (body x) get sig, visit input get sig, visit (output x) get sig]
  | .fnPrimitive (.mk output) _ => .arr #["primitiveFn", visit (output (get P.Next.index)) get sig]
  | .TOnlyMember lower upper => .arr #["member", visit lower get sig, visit upper get sig]
  | .TOnlySelection value => .arr #["select", visit value get sig]
  | .TSingleton pure => .arr #["singleton", visit pure get sig]
  | .onlyTypeDef typ => .arr #["typeDef", visit typ get sig]
  | .ref _ under => .arr #["ref", sig (.inl under.sourceIndex)]
  | .val value => .arr #["val", visit value get sig]
  | .TLater typ => .arr #["later", visit typ get sig]
  | .skip term => .arr #["skip", visit term get sig]
  | .pure value => .arr #["pure", visit value get sig]
  | .apply fnTerm arg => .arr #["apply", visit fnTerm get sig, visit arg get sig]

section
variable {serial}

section
variable {label}

/-- JSON signature of serial syntax, opening each dependent binder at its next context. -/
def astToJson (self : AST serial label) (sigC : Nat → Json) (sigB : String → Json) : Json :=
  visit self (λ _ => .only) (Sum.elim (sigC ∘ ULift.down) sigB)

/-- Equality of caller-supplied signatures, with independently signed reference contexts. -/
def astBEq {otherSerial} (left : AST serial label) (right : AST otherSerial label)
    (sigC : Nat → Json) (sigB : String → Json) (otherSigC : Nat → Json := sigC) : Bool :=
  astToJson left sigC sigB == astToJson right otherSigC sigB

/-- Hash of the same JSON signature used by `astBEq`. -/
def astHash (self : AST serial label) (sigC : Nat → Json) (sigB : String → Json) : UInt64 :=
  hash (astToJson self sigC sigB)

end

/-- Hash of a mixed value-or-type payload's syntax signature. -/
def hashSum (payload : Val serial ⊕ Typ serial) (sigC : Nat → Json) (sigB : String → Json) : UInt64 :=
  match payload with
  | .inl value => astHash value sigC sigB
  | .inr typ => astHash typ sigC sigB

end

end Lp2lc.Active.SysDDiamond
