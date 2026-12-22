# System D_<> Soundness

System D_<> is pure and stateless, with no heap, invariants, or separation logic.

System D_<> is undecidable, but all of its algorithms (e.g. typing, subtyping, compilation, evaluation) are guarded
recursions;
The monotonicity of their guards (fuel/step-index) can be easily proven.

## Rules

- Use full words in all declaration and inductive constructor names coined here (no abbreviations such as `Sem`, `Sub`,
      `Val`, `Ctx`, `Eval`, `Var`, `Lit`, `Fn`, `Sel`, `Compat`); external abbreviations defined outside this directory
      (such as `Trm`, `Typ`, `Val`, `ExeVal`, `ExeBindings`, `Ctx`, `RecOpt`, `SiProp`) may appear only when
      referencing those external declarations or namespaces.
- Place every `Prop` or `SiProp` definition whose subject is a local calculus type (such as `Trm`, `Typ`, `Pure`,
      `Ctx`, `Binded`) under that subject's intrinsic namespace (e.g. `Trm.isSemanticallyTyped`, `Typ.isSubtype`,
      `Pure.isSemanticallyTyped`, `Ctx.isSemanticallySatisfiedBy`), and prefer dot notation at their reference sites
      whenever the receiver is a subject variable (annotating the receiver's implicit binder with its subject type when
      needed for resolution, while keeping prefix form where Lean unfolds the receiver past the `abbrev`—such as bare
      `Pre.AST` constructors, `Binded.apply` results, or pattern-extracted subterms). This namespace rule does not apply
      to external subjects (such as `Nat` or `RecOpt`); keep their predicates in the local namespace rather than
      extending external namespaces.
- Document the purpose of every definition in its docstring.
- When a definition corresponds to a named definition or lemma in another Iris-based library (e.g. gDOT soundness in
      `Blaisorblade/dot-iris`), cite both the upstream library and its corresponding definition/lemma name in a
      docstring footnote (e.g. `[^dot-iris]`).
- Avoid single-letter argument names unless already defined in a nearby `AGENTS.md`; use concrete terminology
      instead (e.g. `serial`, `ctx`, `env`, `typ`, `val`, `term`, `path`, `post`, `fuel`, `step`).
- Keep the three numeric indices distinct in code, comments, and documentation:
    - `serial` for the De Bruijn binder index (`Typ serial`, `Trm serial`, `Ctx.isSemanticallySatisfiedBy`).
    - `fuel` strictly for the operational evaluation bound passed to `Trm.evaluate`, `ExeVal.apply`, and `RecOpt`.
    - `step` for the semantic step index (`SiProp`, `Typ.isSemanticallySatisfiedUpTo`), which strictly decreases at
          later/next steps (`nextStep < step`).
- Keep `Iris.BI.SIProp` (`local stepindex Nat`, `SiProp`, `iprop(...)`, `⊢`, `▷`) for step-indexed predicates and
      judgments (`RecOpt.isSafe`, `Typ.isSemanticallySatisfiedBy`, `Ctx.isSemanticallySatisfiedBy`,
      `Typ.isSemanticSubtype`, `Trm.isSemanticallyTyped`, `Binded.isSatisfiedByPrimitive`,
      `Pure.isSemanticallyTyped`, `Typ.hasSemanticCallResult`).
    - Note: `Iris`'s `SIdx` requires a total order (needed for `BI.later_sExists_false`), whereas our use case only
          relies on downward closure, Kripke implication, `▷`, and well-founded recursion (not `BI` laws, separation
          logic, or `Iris.fixpoint`). If multi-guard or non-linear guards are needed later, `SI` in `SiProp` can be
          generalized to a well-founded partial order (e.g. via a local downward-closed predicate wrapper).
- Do not use `OFE.Contractive` or `Iris.fixpoint` in this module; define `Typ.isSemanticallySatisfiedBy` directly as a
      `SiProp` via step-bounded well-founded recursion (`Typ.isSemanticallySatisfiedUpTo` with `Nat.atNextStep`,
      letting Lean infer termination on `(step, sizeOf typ)`), avoiding contractiveness proofs, Banach fixpoints, and
      binder-level index-equality casts.
