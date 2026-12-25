
### What `iprop(...)` means

`iprop(...)` is a **recursive syntax-rewriting macro**
([Notation.lean](file:///Users/pengcheng/git/__MATH/lp2-lc-lean4/.lake/packages/iris/Iris/Iris/BI/Notation.lean#L18-L49))
that reinterprets standard logical symbols (`True`, `False`, `∧`, `∨`, `→`, `¬`, `∀`, `∃`, …) as connectives of a BI
proposition type (here `SiProp`) instead of Lean's built-in `Prop`.

- Unrecognized subexpressions fall back to ordinary Lean terms.
- `term(t)` explicitly escapes back to ordinary Lean syntax.
- `iprop(...)` pushes through `(P)`, `(P : T)`, `if c then t else e`, `fun xs => P`, and every arm of
    `match ... with | ... => rhs`.
- `iprop% P` is a paren-free version that consumes to the end of the expression.
- The top-level judgment notations **`P ⊢ Q`**, **`⊢ P`**, and **`P ⊣⊢ Q`** automatically wrap their operands in
    `iprop(...)`
    ([BIBase.lean](file:///Users/pengcheng/git/__MATH/lp2-lc-lean4/.lake/packages/iris/Iris/Iris/BI/BIBase.lean#L72),
    [L248-L251](file:///Users/pengcheng/git/__MATH/lp2-lc-lean4/.lake/packages/iris/Iris/Iris/BI/BIBase.lean#L248-L251)).

---

### Core sugars in `BIBase` (available via `import Iris.BI.SIProp`)

Defined in [BIBase.lean](file:///Users/pengcheng/git/__MATH/lp2-lc-lean4/.lake/packages/iris/Iris/Iris/BI/BIBase.lean#L91-L422):

#### 1. Plain intuitionistic logic

| Syntax in `iprop(...)` | Expands to | Meaning on `SiProp` (at `step`) |
|---|---|---|
| `True` / `False` | `BIBase.pure True` / `False` | `True` / `False` |
| `⌜φ⌝` | `BIBase.pure φ` | Lifts a Lean `φ : Prop` (constant in `step`) |
| `P ∧ Q` | `BIBase.and` | `P.holds step ∧ Q.holds step` |
| `P ∨ Q` | `BIBase.or` | `P.holds step ∨ Q.holds step` |
| `P → Q` | `BIBase.imp` | `∀ nextStep ≤ step, P.holds nextStep → Q.holds nextStep` |
| `¬ P` | `iprop(P → False)` | `∀ nextStep ≤ step, ¬ P.holds nextStep` |
| `P ↔ Q` | `BIBase.iff` | `iprop((P → Q) ∧ (Q → P))` |
| `∀ x, P x` | `BIBase.forall` | `∀ x, (P x).holds step` |
| `∃ x, P x` | `BIBase.exists` | `∃ x, (P x).holds step` |

#### 2. Step-indexing / `later` modalities

| Syntax in `iprop(...)` | Expands to | Meaning on `SiProp` (at `step`) |
|---|---|---|
| `▷ P` | `BIBase.later` | `∀ nextStep < step, P.holds nextStep` (`True` at `0`; `P.holds nextStep` at `nextStep + 1`) |
| `▷^[count] P` | `BIBase.laterN count` | `▷` iterated `count` times |
| `▷?b P` | `BIBase.laterN b.toNat` | `▷ P` if `b = true`, else `P` |
| `◇ P` | `BIBase.except0` | `iprop(▷ False ∨ P)` (`True` at `0`, `P` at `step > 0`) |
| `<only0> P` | `BIBase.only0` | `iprop(▷ False → P)` (`P.holds 0`) |

#### 3. Separation-logic / resource sugars (degenerate on `SiProp`)

| Syntax in `iprop(...)` | Meaning in general BI | On `SiProp` |
|---|---|---|
| `emp` | Empty resource | `True` |
| `P ∗ Q` | Separating conjunction | `P ∧ Q` |
| `P -∗ Q` / `P ∗-∗ Q` | Magic wand / bi-wand | `P → Q` / `P ↔ Q` |
| `mP -∗? Q` | Optional wand (`Option PROP`) | `Q` if `none`, `P → Q` if `some P` |
| `<pers> P`, `□ P`, `<affine> P`, `<absorb> P` | Persistence / intuitionistic / affine / absorbing modalities (plus `?b` conditional forms like `□?b P`) | Identity (`P`) on `SiProp` |

---

### Extra sugars in other optional `iris-lean` modules (not part of `SIProp` itself)

Other `iris-lean` modules extend `iprop(...)` with additional instances or `macro_rules`:

- **Plainly modality**: `■ P`, `■?p P` (syntax in
    [BIBase.lean](file:///Users/pengcheng/git/__MATH/lp2-lc-lean4/.lake/packages/iris/Iris/Iris/BI/BIBase.lean#L424-L457);
    `SiProp` instance `id` via `Iris.BI.Sbi` in
    [Sbi.lean](file:///Users/pengcheng/git/__MATH/lp2-lc-lean4/.lake/packages/iris/Iris/Iris/BI/Sbi.lean#L588-L589))
- **Internal equality**: `a ≡ b` ([InternalEq.lean](file:///Users/pengcheng/git/__MATH/lp2-lc-lean4/.lake/packages/iris/Iris/Iris/BI/InternalEq.lean#L29))
- **Big operators**: `[∗list] x ∈ l, P`, `[∧list]`, `[∨list]`, etc. ([BigOp.lean](file:///Users/pengcheng/git/__MATH/lp2-lc-lean4/.lake/packages/iris/Iris/Iris/BI/BigOp/BigOp.lean#L231-L263))
- **Telescope quantifiers**: `∀.. xs, P`, `∃.. xs, P` ([Telescopes.lean](file:///Users/pengcheng/git/__MATH/lp2-lc-lean4/.lake/packages/iris/Iris/Iris/BI/Telescopes.lean#L32-L33))
- **Embeddings**: `⎡P⎤` ([Embedding.lean](file:///Users/pengcheng/git/__MATH/lp2-lc-lean4/.lake/packages/iris/Iris/Iris/BI/Embedding.lean#L45))
- **Updates / invariants / program logic** (irrelevant to `System D_<>`): `|==> P`, `P ==∗ Q`, `|={E₁,E₂}=> P`,
    `l ↦ v`, `AU`, `<<{ ... }>>`.
