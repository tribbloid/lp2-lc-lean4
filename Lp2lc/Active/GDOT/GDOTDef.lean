import «Lp2lc».Active.Parameters

/-!
Source syntax from [Figure 3 of Scala Step-by-Step](https://iris-project.org/pdfs/2020-icfp-dot-final.pdf#page=8)
and the [gDOT v1.0 mechanization](https://github.com/Blaisorblade/dot-iris/blob/v1.0/theories/Dot/syn/syn.v).
Common cases follow [DSubDef.lean](../DSub/DSubDef.lean) and [DTLCDef.lean](../DTLC/DTLCDef.lean).
The `.pure` family encodes prepaths with value and reference bases and chained field selections.
Both kinds of member labels use strings, as in the mechanization.
Type definitions contain source types. Section 5.1 uses stamps in a separate semantic syntax.

The mechanization's primitive extension is adapted to the project's bytecode convention.
`TLit` groups all bytecode values, and unary native `fnPrimitive` values replace the concrete
Int/Boolean operations. Returning function values supports currying. Conditionals use a bytecode
predicate to select between `.fn` thunks, then apply only the chosen thunk.

The guarded forms are recorded below for reference. Section 4 uses them in the typing rules for
recursive self references and type-member selections.
-/

namespace Lp2lc.Active.GDOT

open Lp2lc.Active.Util

inductive Label where
| typ
| val
| pure
| trm
| member
| members

namespace Pre

mutual

/-- A single lexical binder, including object self and dependent type binders. -/
inductive Binder : Parameters → Label → UAST where
| private body {P} (body : P.Next.TRef → AST P.Next l) : Binder P l

/-- Raw gDOT syntax indexed by lexical context and syntactic family.

Case docstrings start with the corresponding Scala code. Shared cases are documented in DSub or DTLC.
-/
inductive AST : Parameters → Label → UAST where
/-- `Any`, the top type. -/
| TTop {P} : AST P .typ
/-- `Nothing`, the bottom type. -/
| TBot {P} : AST P .typ
/-- `S & T`, the intersection of two types. -/
| TAnd {P} (left right : AST P .typ) : AST P .typ
/-- `S | T`, the union of two types. -/
| TOr {P} (left right : AST P .typ) : AST P .typ

| TLit {P} : AST P .typ -- primitive bytecode
| lit {P} (repr : P.B) : AST P .val

| TFn {P} (tIn : AST P .typ) (tOut : Binder P .typ) : AST P .typ -- ∀ x : S. T
| fn {P} (tIn : AST P .typ) (body : Binder P .trm) : AST P .val
-- A unary primitive may return another function value, so application supports currying.
| fnPrimitive {P} (tOut : Binder P .typ) (op : P.B → AST P .val) : AST P .val

/-- `trait R { self => type A; val a: self.A }` illustrates the self binder in `μ self. T`. -/
| TRec {P} (body : Binder P .typ) : AST P .typ -- μ x. T

/-- `{ val a: T }`, a type declaring a named value member. -/
| TField {P} (name : String) (typ : AST P .typ) : AST P .typ
/-- `{ type A >: L <: U }` -/
| TMember {P} (name : String) (lower upper : AST P .typ) : AST P .typ
/-- `p.A`, selecting a named type member through a prepath. -/
| TSel {P} (value : AST P .pure) (name : String) : AST P .typ

/-- `p.type`, the singleton type of the value denoted by the path. -/
| TSingleton {P} (value : AST P .pure) : AST P .typ

/-- `type A = T`, with the name supplied by the enclosing `cons`. -/
| typeDef {P} (typ : AST P .typ) : AST P .member
/-- `val a = p`, defining a value member by a prepath. The enclosing `cons` supplies the name. -/
| pathDef {P} (path : AST P .pure) : AST P .member

/-- `new Object {}` has an empty list of member definitions. -/
| nil {P} : AST P .members
/-- `new Object { val a = p; type A = T }` adds the definition of `a` before the remaining definitions. -/
| cons {P} (name : String) (member : AST P .member) (rest : AST P .members) : AST P .members

/-- `new Object { self => type A = Int; val a: self.A = 0 }` binds self in the ordered member definitions. -/
| obj {P} (body : Binder P .members) : AST P .val -- ν self. { ... }

| val {P} (this : AST P .val) : AST P .pure

/-- `x`, a lexical reference that can serve as the base of a type selection. -/
| ref {P} {P' : Parameters} (carrier : P'.TRef) (under : P'.Under P) : AST P .pure

/-- `p.a`, a field selection that extends a prepath. -/
| pathSel {P} (base : AST P .pure) (name : String) : AST P .pure

-- Reference forms are disabled until their typing rules are settled.
-- Guards recursive type-member reasoning in gDOT, even for immutable objects.
-- Interpreter fuel bounds a run; it does not remove this guard from the original typing rules.
-- | TLater {P} (typ : AST P .typ) : AST P .typ -- ▷ T
-- gDOT's `coerce`: e : ▷ T gives skip e : T, paying one extra reduction step.
-- | skip {P} (term : AST P .trm) : AST P .trm

| pure {P} (this : AST P .pure) : AST P .trm
| apply {P} (fn arg : AST P .trm) : AST P .trm
/-- `e.a`, a term-level field projection whose receiver can be any term. -/
| proj {P} (base : AST P .trm) (name : String) : AST P .trm

end

namespace Binder

def mk := @body

/-- Open a binder under the index encoding's reference contract. -/
def apply {P l} (self : Binder P l) (carrier) :=
  match self with
  | .body code => code carrier

end Binder

end Pre

end Lp2lc.Active.GDOT
