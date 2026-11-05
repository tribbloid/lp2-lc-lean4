import «Lp2lc».Active.Parameters

/-!
Syntax adapted from [DSub](https://github.com/Blaisorblade/dot-iris/blob/master/theories/DSub/syn/syn.v).
As in GDOT, `Parameters` supplies bytecode and lexical references; `TLit` generalizes integers.
Source `onlyTypeDef` values replace semantic stamps. The sole type member needs no name or separate path.
-/

namespace Lp2lc.Active.DSub

open Lp2lc.Active.Util

namespace Pre

mutual

/-- A single lexical binder for functions and dependent result types. -/
inductive Binder : Parameters → Label → UAST where
| private body {P} (body : P.Next.TRef → AST P.Next l) : Binder P l

/-- System D_Sub (AKA System D_SubSup in the original DOT paper)

extension to System D that supports subtyping semilattice (defined through the only type member, because structural typing).

The original System D_Sub (only supports subtyping tree) was deliberately omitted by gDOT article for being trivial

Docstring of each case always starts with Scala code it encodes. If missing, the case is already explained in DTLC.
-/
inductive AST : Parameters → Label → UAST where
| TTop {P} : AST P .typ
| TBot {P} : AST P .typ

| TLit {P} : AST P .typ
| lit {P} (repr : P.B) : AST P .val

| TFn {P} (tIn : AST P .typ) (tOut : Binder P .typ) : AST P .typ
| fn {P} (tIn : AST P .typ) (body : Binder P .trm) : AST P .val
| fnPrimitive {P} (tOut : Binder P .typ) (op : P.B → AST P .val) : AST P .val

/-- `{ type Type >: L <: U }` -/
| TOnlyMember {P} (lower upper : AST P .typ) : AST P .typ
/-- `value.Type`, selecting the sole type member of a stable pure expression. -/
| TOnlySelection {P} (value : AST P .pure) : AST P .typ
/-- `new { type Type = T }` -/
| onlyTypeDef {P} (typ : AST P .typ) : AST P .val

| val {P} (this : AST P .val) : AST P .pure

/-- Lexical references are pure expressions and may occur in type selections. -/
| ref {P} {P' : Parameters} (carrier : P'.TRef) (under : P'.Under P) : AST P .pure

-- Upstream guarded forms are deferred, as in GDOT, until their typing rules are settled.
-- | TLater {P} (typ : AST P .typ) : AST P .typ -- ▷ T
-- | skip {P} (term : AST P .trm) : AST P .trm

| pure {P} (this : AST P .pure) : AST P .trm
| apply {P} (fn arg : AST P .trm) : AST P .trm

end

namespace Binder

def mk := @body

/-- Open a binder under the index encoding's reference contract. -/
def apply {P l} (self : Binder P l) (carrier) :=
  match self with
  | .body code => code carrier

end Binder

end Pre

end Lp2lc.Active.DSub
