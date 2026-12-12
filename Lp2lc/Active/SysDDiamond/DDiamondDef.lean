import «Lp2lc».Active.Parameters

/-!
Syntax for System D_<> (`D_diamond`), adapted from [Ddia.v](../../../original/dot/stable/Ddia.v)
on top of [DSubDef.lean](../DSub/DSubDef.lean).
It extends `DSub` (`DSubSup` / `D<:>`) with intersection (`TAnd`) and union (`TOr`) types,
turning the `TTop`/`TBot`-bounded subtyping order into a bounded lattice while keeping a single
unnamed type member and identical value, pure-expression, and term syntax.
As in `DSub` and `GDOT`, `Parameters` supplies bytecode and lexical references, and `TLit`
generalizes primitive literals. As in `DSub`, `onlyTypeDef` directly encodes `{ Type = T }`
(`trm_mem` in `Ddia.v`), rather than using `dot-iris`/gDOT semantic stamps.

Rules (for `SysDDiamond` type inference and subtyping):

- **No BCD function-intersection collapse:** Do not reduce `(A1 => B1) & (A2 => B2)` into a single
  `TFn` (e.g. `(A1 | A2) => (B1 & B2)`). For example, in Scala 3, `(A1 => A1) & (A2 => A2)` stays
  unreduced as a strict common supertype of both `(A1 | A2) => (A1 & A2)` and the dependent function
  `(x: A1 | A2) => x.type` (more generally, any `(x: A1 | A2) => T(x)` satisfying `T(x) <: B1` on
  `A1` and `T(x) <: B2` on `A2`). Resolve applications `apply f a` at the call site against the
  inferred argument type: for `TAnd`, require at least one matching branch and intersect the
  instantiated outputs of all matching branches; for `TOr`, require all branches to match and take
  the union of their instantiated outputs.
- **No syntactic normal form required from term type inference:** `AST.infer` need not canonicalize
  lattice or alias syntax such as `A & B` vs `B & A`, `T & T` vs `T`, or `x.Type` vs an alias.
  The downstream egglog-style implication/equivalence solver equates these ASTs.
- **Uninhabited cross-branch bad bounds in `TAnd`:** A `TAnd` of two member types,
  `{ type Type >: L1 <: U1 } & { type Type >: L2 <: U2 }`, implies the tightened member type
  `{ type Type >: (L1 | L2) <: (U1 & U2) }`. For aliases, the intersection
  `{ type Type = S } & { type Type = T }` implies `{ type Type >: (S | T) <: (S & T) }`.
  A concrete member argument must satisfy both bounds in the calling context, where an inconsistent
  interval is uninhabited. Annotation resolution and application merging retain these intervals
  because substitution or narrowing can introduce inconsistent bounds.
- **Transitivity and semilattice coherence under vacuous bounds:** Reflexivity, transitivity, and
  the bounded distributive lattice laws apply in every context, including vacuous lambda or self
  binders and inconsistent member bounds. Scala 3 violates transitivity in
  [Counterexample.scala](../../../Tests/Example/__VacuousBound/Counterexample.scala).
  A binding `x : { type Type >: L <: U }` implies `L <: x.Type <: U` and hence `L <: U`
  (`Case0`–`Case2`). Member selection uses member subsumption (`has_sub` in `Ddia.v`), and
  application uses typing subsumption (`typing_sub`), including under vacuous `TBot` binders.
  For example, under `x : { type Type >: Lower <: Upper }` and `y : Lower`, `y` also inhabits
  `Upper`, so `y.Type` inherits `Upper`'s bounds. In particular, dependent function subtypings
  `DepA <: DepB <: DepC` entail `DepA <: DepC`.
- **Dependent-application avoidance:** Applies when `apply f a` passes a computed term, inline value,
  or runtime import to `(x: S) => T(x)`. Eliminate `x` from `T(x)` using the inferred
  type and member bounds of `a` according to variance (matching Scala 3 avoidance). Replace
  `x.Type` with its inferred upper bound `U` in covariant positions (e.g. `TFn` output,
  `TOnlyMember` upper bound, `TAnd`/`TOr` operands) and with its inferred lower bound `L` in
  contravariant positions (e.g. `TFn` input, `TOnlyMember` lower bound). For example, given
  `a: { type Type >: L <: U }`, `x.Type` widens to `U`, `x.Type => R` widens to `L => R`, and
  `{ type Type = x.Type }` widens to `{ type Type >: L <: U }`; if contravariant avoidance inverts
  a nested `TOnlyMember` to `{ type Type >: U <: L }` with `U </: L`, collapse that contravariant
  type to `TBot` (`Nothing`).
- **Undecidability accepted; target relative completeness over checking:** Both type checking and
  type inference are undecidable in System D_<>, DOT, and Scala (subtyping is already undecidable
  in `DSub`), so inference and subtyping remain fuel-bounded semi-decision procedures. The design
  goal is to eliminate cases where type checking against a target type `T` succeeds while bottom-up
  term type inference fails (i.e. whenever checking `e : T` succeeds, inference should produce an
  `S` with `S <: T` in the solver, relying on explicit type annotations on `fn`, `fnPrimitive`, and
  `onlyTypeDef`).
-/

namespace Lp2lc.Active.SysDDiamond

open Lp2lc.Active.Util

namespace Pre

mutual

/-- A single lexical binder for functions and dependent result types. -/
inductive Binder : (P : Parameters) → (l : Label) → UAST where
| private body {P l} (body : (carrier : P.Next.TRef) → AST P.Next l) : Binder P l

/-- System D_<> (`D_diamond`): `DSub` (`DSubSup`) extended with intersection and union types
to form a bounded subtyping lattice over the single unnamed type member.

Docstring of each case always starts with Scala code it encodes. If missing, the case is already
explained in `DSub` or `DTLC`.
-/
inductive AST : (P : Parameters) → (l : Label) → UAST where
/-- `Any`, the top type. -/
| TTop {P} : AST P .typ
/-- `Nothing`, the bottom type. -/
| TBot {P} : AST P .typ
/-- `S & T`, the intersection of two types. -/
| TAnd {P} (left right : AST P .typ) : AST P .typ
/-- `S | T`, the union of two types. -/
| TOr {P} (left right : AST P .typ) : AST P .typ

| TLit {P} : AST P .typ
| lit {P} (repr : P.B) : AST P .val

| TFn {P} (tIn : AST P .typ) (tOut : Binder P .typ) : AST P .typ
| fn {P} (tIn : AST P .typ) (body : Binder P .trm) : AST P .val
| fnPrimitive {P} (tOut : Binder P .typ) (op : (repr : P.B) → AST P .val) : AST P .val

/-- `{ type Type >: L <: U }` -/
| TOnlyMember {P} (lower upper : AST P .typ) : AST P .typ
/-- `value.Type`, selecting the sole type member of a stable pure expression. -/
| TOnlySelection {P} (value : AST P .pure) : AST P .typ
/-- `new { type Type = T }` -/
| onlyTypeDef {P} (typ : AST P .typ) : AST P .val

| val {P} (this : AST P .val) : AST P .pure

/-- `x`, a lexical reference; pure expressions may occur in type selections. -/
| ref {P} {P' : Parameters} (carrier : P'.TRef) (under : P'.Under P) : AST P .pure

-- Guarded forms from gDOT are deferred, as in DSub and GDOT, until their typing rules are settled.
-- | TLater {P} (typ : AST P .typ) : AST P .typ -- ▷ T
-- | skip {P} (term : AST P .trm) : AST P .trm

| pure {P} (this : AST P .pure) : AST P .trm
| apply {P} (fn arg : AST P .trm) : AST P .trm

end

namespace Binder

def mk := @body

/-- Open a binder under the index encoding's reference contract. -/
def apply {P l} (self : Binder P l) (carrier : P.Next.TRef) : AST P.Next l :=
  match self with
  | .body code => code carrier

end Binder

end Pre

end Lp2lc.Active.SysDDiamond
