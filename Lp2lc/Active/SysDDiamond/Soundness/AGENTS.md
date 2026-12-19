# System D_<> Soundness

System D_<> is pure and stateless, with no heap, invariants, or separation logic.

## Rules

- Avoid single-letter argument names unless already defined in a nearby `AGENTS.md`; use concrete terminology
      instead (e.g. `depth`, `ctx`, `env`, `typ`, `val`, `term`, `path`, `post`, `fuel`, `step`).
- Do not use `Iris`, `SiProp`, `OFE.Contractive`, `Iris.fixpoint`, or `iprop(...)` in this module.
- Define semantic types and judgments directly in Lean `Prop` with an explicit step index `step : Nat`
      (e.g. `semVal env typ step val : Prop`, `semCtx depth ctx env step : Prop`, `safe post run step : Prop`).
- Preserve downward closure (step-index monotonicity) directly in the logical relation rather than wrapping
      predicates in a step-indexed proposition carrier:
    - Guard jumps to stored types (`.TOnlyMember`, `.TOnlySelection`) and `.TLater` with `∀ innerStep < step, ...`.
    - Guard contravariant function inputs (`.TFn`) with `∀ callStep ≤ step, ...`.
- Define `semVal` by direct well-founded recursion on `(step, typ.depth)` so it unfolds directly without a
      separate contractiveness proof or unfolding lemma. Because `safe` only queries its postcondition at
      `callStep - 3 ^ fuel < callStep` (since `3 ^ fuel ≥ 1`), `Pre.AST.depth` only needs to recurse on `.TAnd`,
      `.TOr`, and `.TFn` input, avoiding binder-level index-equality casts.
- State semantic judgments (`SemSub`, `SemTyped`, `SemPure`, `SemCall`, `PrimitiveSound`) directly over
      `semCtx depth ctx env step → ...` without redundant inner `∀ callStep ≤ step` quantification, relying on
      downward closure of `semCtx`.
