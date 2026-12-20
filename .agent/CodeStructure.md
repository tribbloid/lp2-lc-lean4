### Code & File Structure

- All Lean production files and modules should be under [this](../Lp2lc/Active) module.
- All Lean test files and modules should be under [this](../Tests) module.
- A Lean source directory may contain these files:
    - Lean source code:
        - `<module-name>Def.lean`: definitions, types, and supporting data structures.
        - `Hash.lean`: runtime JSON signatures, signature equality, and hashing for the module's syntax.
        - `Conjecture.lean` (or module-specific conjecture files): `Prop`-valued conjecture and proposition definitions
              (no proof bodies).
        - `Proof/`: subdirectory of proof files (`theorem` proofs and proof-internal helper lemmas) mirroring
              conjecture filenames in the same directory; permanent proof files are listed in the parent module's
              `mod.lean`.
        - `Auxiliary.lean`: non-proof helper definitions and utilities (no proof bodies).
        - `mod.lean`: module aggregator; active imports compile modules, while import comments record
              disabled modules.
    - Markdown:
        - `AGENTS.md`: module-specific rules and conventions.
        - `TODO.md`: issues that can be fixed now or later.
        - `DEFECT.md`: defects of the current code that must be fixed immediately (otherwise will block or negatively
          affect the current task).

#### Issue Format

For all issues in markdown files:

- Each issue is a `- [ ]` or `- [x]` checkbox followed by a short name and indented fields:
    - **Summary:** Short description.
    - **Position:** Path to the problematic code and/or block comment that explains the issue, e.g.
      `src/path/to/file.lean (issue_summary)`.
      The block comment must be consistent with both code and documentation; every symbol should be annotated with a
      variable name in the code. The block comment should have the following sections:
        - always start with `TODO: issue_summary`.
        - detailed explanation.
        - recommended fix (if applicable).
    - **Refutation:** Path to the formal lean counterexample(s) & test case(s) that confirms & elaborates the issue.
- Delete the issue only when committing the fixed code.
