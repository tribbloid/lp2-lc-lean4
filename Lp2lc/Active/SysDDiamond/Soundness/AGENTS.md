# System D_<> Soundness

System D_<> is pure and stateless, with no heap, invariants, or separation logic.

## Rules

- Avoid single-letter argument names unless already defined in a nearby `AGENTS.md` (such as the step index `j`
      below); use concrete terminology instead (e.g. `depth`, `ctx`, `env`, `typ`, `val`, `term`, `path`, `post`,
      `fuel`).
- Do not use `Iris`, `SiProp`, `OFE.Contractive`, `Iris.fixpoint`, or `iprop(...)` in this module.
- Define semantic types and judgments directly in Lean `Prop` with an explicit step index `j : Nat`
      (e.g. `semVal env typ j val : Prop`, `semCtx depth ctx env j : Prop`, `safe post run j : Prop`).
- Preserve downward closure (step-index monotonicity) directly in the logical relation rather than wrapping
      predicates in a step-indexed proposition carrier:
    - Guard jumps to stored types (`.TOnlyMember`, `.TOnlySelection`) and `.TLater` with `∀ j' < j, ...`.
    - Guard contravariant function inputs (`.TFn`) with `∀ j' ≤ j, ...`.
- Define `semVal` by direct well-founded recursion on `(j, typ.depth)` so it unfolds directly without a
      separate contractiveness proof or unfolding lemma. Because `safe` only queries its postcondition at
      `j' - 3 ^ fuel < j'` (since `3 ^ fuel ≥ 1`), `Pre.AST.depth` only needs to recurse on `.TAnd`, `.TOr`, and
      `.TFn` input, avoiding binder-level index-equality casts.
- State semantic judgments (`SemSub`, `SemTyped`, `SemPure`, `SemCall`, `PrimitiveSound`) directly over
      `semCtx depth ctx env j → ...` without redundant inner `∀ j' ≤ j` quantification, relying on downward closure of
      `semCtx`.
