# System D_<> Soundness

System D_<> is pure and stateless, with no heap, invariants, or separation logic.

Type checking and subtyping in System D_<> are undecidable. Evaluation uses fuel, and semantic type interpretation
uses a step index. More fuel preserves completed evaluations. A semantic predicate that holds at a given step
also holds at smaller steps.

## Rules

- In Scala examples and semantic arguments, trace each `.ref` to a function parameter or, where supported, a recursive
      self binder. A local `val` introduces no new binder. Follow the value or selection it names.
      For `val x: { type Type = Any } = new { type Type = Any }`, encode `x.Type` as
      `.TOnlySelection (.val (.onlyTypeDef .TTop))`. In `def keep(x: { type Type }): x.Type => x.Type = y => y`,
      `x` is a parameter. When comparing closures, distinguish the open type `x.Type` from its interpretation at a call.
- Use full words in all declaration and inductive constructor names coined here (no abbreviations such as `Sem`, `Sub`,
      `Val`, `Ctx`, `Eval`, `Var`, `Lit`, `Fn`, `Sel`, `Compat`); external abbreviations defined outside this directory
      (such as `Trm`, `Typ`, `Val`, `ExeVal`, `ExeTyp`, `ExeBindings`, `CompilerTyp`, `CompilerCtx`, `RecOpt`, `SiProp`)
      may appear only when referencing those external declarations or namespaces.
- Place every `Prop` or `SiProp` definition whose subject is a local calculus type (such as `Trm`, `Typ`, `Pure`,
      `ExeVal`, `ExeTyp`, `CompilerTyp`, `ExeBindings`, `Binded`) under that subject's intrinsic namespace (e.g.
      `Trm.isSemanticallyTyped`, `CompilerTyp.isSubtype`, `Pure.isTyped`, `ExeVal.canInhabit`,
      `ExeBindings.canInhabit`). Once `instance : LE CompilerTyp` is declared after `CompilerTyp.isSubtype`'s `mutual`
      inductive block, write applied `CompilerTyp.isSubtype` propositions with `≤` (`LE.le`; inside that `mutual` block
      use dot notation `.isSubtype`, and keep `CompilerTyp.isSubtype` for the `LE` instance, recursor, and constructor
      projections). At all other predicate application sites, use dot notation whenever the receiver is a subject
      variable or a dedicated `ExeVal`/`CompilerTyp`/`ExeTyp` `structure` expression—including structure updates
      (`{ target with ... }`), `captured` lookups, and type-ascribed anonymous constructors or constructor-result
      updates (`(⟨...⟩ : CompilerTyp)`, `(⟨...⟩ : ExeVal)`, `({ ... with ... } : CompilerTyp)`), even when the
      ascription is slightly longer than prefix form (annotating an implicit binder with its subject type only when
      Lean cannot infer it, while keeping prefix form only for partial applications without a receiver, cross-module
      `open private` predicates, and `abbrev`-unfolded `Pre.AST`/`Binded`/`NatBindings` expressions such as bare
      constructors, `Binded.apply`/`NatBindings.set` results, `Scoped.captured` fields on `ExeVal`, or
      pattern-extracted subterms). This namespace rule does not apply to external subjects outside the project (such
      as `Nat`); keep their predicates in the local namespace rather than extending external namespaces (project-local
      utilities like `RecOpt` may still host dot-notation predicates such as `RecOpt.isSafe`).
- Document the purpose of every definition in its docstring.
- When a definition corresponds to a named definition or lemma in another Iris-based library (e.g. gDOT soundness in
      `Blaisorblade/dot-iris`), cite both the upstream library and its corresponding definition/lemma name in a
      docstring footnote (e.g. `[^dot-iris]`).
- Avoid single-letter argument names unless already defined in a nearby `AGENTS.md`; use concrete terminology
      instead (e.g. `serial`, `ctx`, `env`, `typ`, `val`, `term`, `path`, `post`, `fuel`, `step`).
- Keep the three numeric indices distinct in code, comments, and documentation:
    - `serial` for the De Bruijn binder index (`Typ serial`, `Trm serial`, `ExeBindings.canInhabit`).
    - `fuel` strictly for the operational evaluation bound passed to `Trm.evaluate`, `ExeVal.apply`, and `RecOpt`.
    - `step` for the semantic step index (`Nat` in `RecOpt.isSafe`, `ExeVal.canInhabit`, `ExeBindings.canInhabit`,
          and `Proof/` `SiProp` wrappers), which strictly decreases at later/next steps (`nextStep < step`).
- Split step-indexed predicates and judgments between specification modules and `Proof/`:
    - Specification modules (`SemType.lean`, `SemTyping.lean`, `Conjecture.lean`) define pure step-indexed `holds`
          predicates (`... → Nat → Prop`, namely `RecOpt.isSafe`, `ExeVal.canInhabit`, `ExeBindings.canInhabit`) and
          `Prop`-valued judgments (`CompilerTyp.isSemanticSubtype`, `Trm.isSemanticallyTyped`,
          `Binded.isSatisfiedByPrimitive`) without `SiProp`, `iprop(...)`, `⊢`, `closed` proofs, or extra step-budget
          typeclasses (use `Nat` for `step`).
    - `Proof/` wraps those `holds` predicates into `Iris.BI.SIProp` (`local stepindex Nat`, `SiProp`, `iprop(...)`,
          `⊢`, `▷`) by proving downward closure (`closed`) directly over the specification `holds` definitions
          without repeating their algorithms.
    - Note: `Iris`'s `SIdx` requires a total order (needed for `BI.later_sExists_false`), whereas our use case only
          relies on downward closure, Kripke implication, `▷`, and well-founded recursion (not `BI` laws, separation
          logic, or `Iris.fixpoint`). If multi-guard or non-linear guards are needed later, `SI` in `SiProp` can be
          generalized to a well-founded partial order (e.g. via a local downward-closed predicate wrapper).
- Do not use `OFE.Contractive` or `Iris.fixpoint`. Define `ExeVal.canInhabit` directly as a step-indexed `Nat → Prop`
      predicate via well-founded recursion on `(step, sizeOf typ.value)`, avoiding contractiveness proofs, Banach
      fixpoints, auxiliary step-bound wrappers, and binder-level index-equality casts.
- Keep only conjecture statements in `__Scaffold/`. Pair them one-to-one with the named private semantic
      compatibility theorems in `Proof/`. Exclude the mutual fundamental proof. Include every other private theorem
      whose conclusion directly applies `CompilerTyp.isSemanticSubtype`, `Pure.isSemanticallyTyped`,
      `Pure.isDisjunctivelyTyped`, `CompilerTyp.hasSemanticCallResult` or `Trm.isSemanticallyTyped`.
    - Reuse the judgments from the proof modules. Match the full proposition, including implicit parameters,
          hypotheses and conclusion. Keep independent judgments and proof bodies out of the scaffold.
    - Synchronize additions, renames, revisions and removals on either side in the same task. Check coverage
          in both directions and verify each pair's type in Lean. Keep the scaffold out of the aggregator and build it
          separately with `lake build Lp2lc/Active/SysDDiamond/Soundness/__Scaffold/SemTyping.lean`.
- Keep `Conjecture.lean` and `Tests/Example/Conjecture.scala` synchronized in the same task (in an immediately paired
      commit) whenever declarative judgments or constructors (`CompilerTyp.isSubtype`, `Pure.isTyped`,
      `CompilerTyp.hasCallResult`, `Trm.isTyped`) are added, renamed, reordered, or semantically revised:
    - Maintain 1-to-1 correspondence in object/method names, order, and semantics across `Subtyping`, `PureTyping`,
          `Call`, and `Typing`, without using higher-kinded type constructors absent from System D_<>.
    - When Scala 3 cannot mirror a rule directly (such as eager function-body checking, non-narrowing structural method
          subtyping, primitive soundness, or `TLater`/`skip`), verify the limitation where feasible and document the
          exact difference in `Conjecture.lean`'s module header docstring.
    - Verify both `lake build` and `sbt compile` after revising the pair.
