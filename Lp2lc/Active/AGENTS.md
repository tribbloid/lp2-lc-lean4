# Active Lean Modules

## Rules

- Never define and prove a conjecture or proposition in the same file; follow the `Conjecture.lean` / `Proof/` layout
      in [CodeStructure.md](../../.agent/CodeStructure.md).
    - In **Conjecturing** tasks, state conjectures and propositions as `Prop`-valued declarations (no `theorem` or
      `sorry`) in their source file.
    - In **Proving/Discharging/Refuting** tasks, prove conjectures as `theorem`s in the sibling `Proof/` directory.
    - Proof obligations (such as `Prop` fields, subtype predicates, or `Prop`-valued conjecture definitions) are
      specifications, not proof bodies, and may appear anywhere.
    - Inline proof terms/tactics inside non-conjecture `def`s for embedded obligations (such as structure `Prop`
      fields, `Subtype` witnesses, or `decreasing_by`) are allowed; standalone propositions and conjectures must
      still keep their `theorem` proofs in `Proof/`.
    - Apply the same separation inside `__Scaffold/` (`__Scaffold/` conjectures and `__Scaffold/Proof/` proofs).
