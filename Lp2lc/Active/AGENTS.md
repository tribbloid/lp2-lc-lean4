# Active Lean Modules

## Rules

- Never define and prove a conjecture or proposition in the same file.
    - State conjectures and propositions as `Prop`-valued declarations (e.g., `def`, `abbrev`, or `structure` of type
      `Prop`, with no `theorem` declarations or `sorry` placeholders) in their conjecture/source file.
    - Place proof bodies (proving those conjectures as `theorem`s, along with any proof-internal helper lemmas) in a
      `Proof/` subdirectory under the same directory as the conjecture file, mirroring the conjecture filename (e.g.,
      `<Name>.lean` -> `Proof/<Name>.lean`), and list permanent proof files in the parent module's `mod.lean`.
    - Proof obligations (such as `Prop` fields, subtype predicates, or conjecture/theorem types) are specifications,
      not proof bodies, and may appear anywhere; only proof bodies must be separated into `Proof/`.
    - Apply this same separation inside `__Scaffold/` (conjectures in `__Scaffold/` and their proofs in
      `__Scaffold/Proof/`).
    - This rule is scoped to `Lp2lc/Active/` (exempting `Lp2lc/WadlerFest2016/` and `Lp2lc/Experiments/`). Existing
      violations under `Lp2lc/Active/` (including machine-generated `STLC_minimal/`, which must be regenerated via
      `.agent/script/gen_stlc_minimal.sh` after updating `STLC/`) will be migrated in follow-up commits.
