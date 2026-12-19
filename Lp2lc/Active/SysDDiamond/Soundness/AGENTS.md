# System D_<> Soundness

System D_<> is pure and stateless, with no heap, invariants, or separation logic.

## Rules

- Do not use `Iris`, `SiProp`, `OFE.Contractive`, `Iris.fixpoint`, or `iprop(...)` in this module.
- Define semantic types and judgments directly in Lean `Prop` with an explicit step index `j : Nat`
      (e.g. `semVal ρ typ j v : Prop`, `semCtx depth Γ ρ j : Prop`, `safe Φ run j : Prop`).
- Preserve downward closure (step-index monotonicity) directly in the logical relation rather than wrapping
      predicates in a step-indexed proposition carrier:
    - Guard jumps to stored types (`.TOnlyMember`, `.TOnlySelection`) and `.TLater` with `∀ j' < j, ...`.
    - Guard contravariant function inputs (`.TFn`) with `∀ j' ≤ j, ...`.
- Define `semVal` by direct well-founded recursion on `(j, typ.depth)` so it unfolds directly without a
      separate contractiveness proof or unfolding lemma. Because `safe` only queries its postcondition at
      `j' - 3 ^ k < j'` (since `3 ^ k ≥ 1`), `Pre.AST.depth` only needs to recurse on `.TAnd`, `.TOr`, and
      `.TFn` input, avoiding binder-level index-equality casts.
- State semantic judgments (`SemSub`, `SemTyped`, `SemPure`, `SemCall`, `PrimitiveSound`) directly over
      `semCtx n Γ ρ j → ...` without redundant inner `∀ j' ≤ j` quantification, relying on downward closure of
      `semCtx`.
