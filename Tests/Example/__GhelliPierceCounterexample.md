# Ghelli-Pierce `step` Implication / Subtyping DAG

Implication and subtyping DAG for `Elaborated.step(x: TypeSub[ExpandingBound]): TypeSub[x.Only]` in
[__GhelliPierceCounterexample.scala](./__GhelliPierceCounterexample.scala):

- **Solid downward arrow (`Super --> Sub`)**: proven subtyping `Sub <:< Super` (`Super >:> Sub`), so any solid downward
  path establishes `Sub <:< Super` by transitivity.
- **Dotted downward arrow (`Super -.-> Sub`)**: subtyping goal `Sub <:< Super` to be inspected / reduced.
- Comparing both `apply` return types `x.Only` at `z: TypeSub[xNext.Only]` substitutes `z` on both sides, so
  `summon[z.Only <:< z.Only]` holds by reflexivity at node `z.Only`.

```mermaid
flowchart TD
    %% Core Ghelli-Pierce spine (Only / ExpandingBound / Negate2)
    neg2XNext["Negate2[xNext.Only]"]
    neg2X["Negate2[x.Only]"]
    expBound["ExpandingBound"]
    xOnly["x.Only"]
    xNextOnly["xNext.Only"]
    zOnly["z.Only"]

    neg2XNext -->|"contravariant Negate2"| neg2X
    neg2X -.->|"entry goal"| xOnly
    neg2X -.->|"promote LHS"| expBound
    expBound -->|"summon"| xOnly
    xOnly -->|"bound of xNext"| xNextOnly
    neg2XNext -.->|"next step goal"| xNextOnly
    xNextOnly -->|"bound of z"| zOnly

    %% Covariant apply(xNext) result goal
    nRhsTyp["Negate[xNext.Only]"]
    nLhsTyp["Negate[Negate2[xNext.Only]]"]

    nRhsTyp -.->|"apply(xNext) goal"| nLhsTyp

    %% Member In / TypeSub bounds
    lhsIn["lhs.In"]
    rhsIn["rhs.In"]
    nLhsIn["nLhs.In"]
    nRhsIn["nRhs.In"]
    tsAny["TypeSub[Any]"]
    tsNeg2XNext["TypeSub[Negate2[xNext.Only]]"]
    tsX["TypeSub[x.Only]"]
    tsXNext["TypeSub[xNext.Only]"]

    lhsIn -->|"summon"| tsAny
    tsAny -->|"summon"| tsX
    rhsIn -->|"summon"| tsX
    tsAny -->|"covariant TypeSub"| tsNeg2XNext
    tsX -->|"covariant TypeSub"| tsXNext

    nLhsIn -->|"summon"| tsNeg2XNext
    nRhsIn -->|"summon"| tsXNext
    nLhsIn -.->|"In goal"| tsXNext
    tsNeg2XNext -.->|"reduce In"| tsXNext
```
