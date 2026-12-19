# System D_<> Soundness

System D_<> is pure and stateless, with no heap, invariants, or separation logic.

## Rules

- Avoid single-letter argument names unless already defined in a nearby `AGENTS.md`; use concrete terminology
      instead (e.g. `depth`, `ctx`, `env`, `typ`, `val`, `term`, `path`, `post`, `fuel`, `step`).
- Always use `fuel` (never `depth`) in code, comments, and documentation for the operational recursion bound passed to
      `eval`, `applyVal`, and `RecOpt`; reserve `depth` strictly for serial binding scope (`Typ depth`, `Trm depth`,
      `semCtx depth ...`) and syntactic AST nesting (`Pre.AST.depth`).
- Keep `Iris.BI.SIProp` (`local stepindex Nat`, `SiProp`, `iprop(...)`, `⊢`, `▷`) for step-indexed predicates and
      judgments (`safe`, `semVal`, `semCtx`, `SemSub`, `SemTyped`, `PrimitiveSound`, `SemPure`, `SemCall`).
- Do not use `OFE.Contractive` or `Iris.fixpoint` in this module; define `semVal` directly as a `SiProp` via
      step-bounded well-founded recursion (`semValUpTo` on `(step, typ.depth)` with `atPrev`), avoiding
      contractiveness proofs, Banach fixpoints, and binder-level index-equality casts. Because `safe` only queries its
      postcondition at `step - 3 ^ fuel < step` (since `3 ^ fuel ≥ 1`), `Pre.AST.depth` only needs to recurse on
      `.TAnd`, `.TOr`, and `.TFn` input.
