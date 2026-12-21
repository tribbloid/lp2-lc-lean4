# System D_<> Soundness

System D_<> is pure and stateless, with no heap, invariants, or separation logic.

System D_<> is undecidable, but all of its algorithms (e.g. typing, subtyping, compilation, evaluation) are guarded
recursions;
The monotonicity of their guards (fuel/step-index) can be easily proven.

## Rules

- Use full words (no abbreviations such as `Sem`, `Sub`, `Val`, `Ctx`, `Eval`, `Var`, `Lit`, `Fn`, `Sel`, `Compat`)
      in all definitions and inductive constructors defined here; only abbreviations defined outside this directory
      (such as `Trm`, `Typ`, `Pure`, `Val`, `Binded`, `ExeVal`, `ExeBindings`, `Ctx`, `RecOpt`, `SiProp`) may appear.
- Place every `Prop` or `SiProp` definition under the intrinsic namespace of the subject whose property it describes
      (e.g. a property of a term under `Trm`, of a type under `Typ`, of a pure path under `Pure`, of a context under
      `Ctx`).
- Document the purpose of every definition in its docstring.
- When a definition corresponds to a named definition or lemma in another Iris-based library (e.g. gDOT soundness in
      `Blaisorblade/dot-iris`), cite that upstream name in a docstring footnote (`[^dot-iris]`).
- Avoid single-letter argument names unless already defined in a nearby `AGENTS.md`; use concrete terminology
      instead (e.g. `serial`, `ctx`, `env`, `typ`, `val`, `term`, `path`, `post`, `fuel`, `step`).
- Keep the three numeric indices distinct in code, comments, and documentation:
    - `serial` for the De Bruijn binder index (`Typ serial`, `Trm serial`, `semCtx serial ...`).
    - `fuel` strictly for the operational evaluation bound passed to `eval`, `applyVal`, and `RecOpt`.
    - `step` for the semantic step index (`SiProp`, `semValUpTo`), which strictly decreases at later/next steps
          (`nextStep < step`).
- Keep `Iris.BI.SIProp` (`local stepindex Nat`, `SiProp`, `iprop(...)`, `⊢`, `▷`) for step-indexed predicates and
      judgments (`safe`, `semVal`, `semCtx`, `SemSub`, `SemTyped`, `PrimitiveSound`, `SemPure`, `SemCall`).
    - Note: `Iris`'s `SIdx` requires a total order (needed for `BI.later_sExists_false`), whereas our use case only
          relies on downward closure, Kripke implication, `▷`, and well-founded recursion (not `BI` laws, separation
          logic, or `Iris.fixpoint`). If multi-guard or non-linear guards are needed later, `SI` in `SiProp` can be
          generalized to a well-founded partial order (e.g. via a local downward-closed predicate wrapper).
- Do not use `OFE.Contractive` or `Iris.fixpoint` in this module; define `semVal` directly as a `SiProp` via
      step-bounded well-founded recursion (`semValUpTo` with `atNext`, letting Lean infer termination on
      `(step, sizeOf typ)`), avoiding contractiveness proofs, Banach fixpoints, and binder-level index-equality
      casts.
