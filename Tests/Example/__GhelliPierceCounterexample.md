# Ghelli-Pierce `step` Implication / Subtyping DAG

Implication and subtyping DAG for `Elaborated.step(x: TypeSub[ExpandingBound]): TypeSub[x.Only]` in
[__GhelliPierceCounterexample.scala](./__GhelliPierceCounterexample.scala):

- **Solid downward arrow (`Super --> Sub`)**: proven subtyping `Sub <:< Super` (`Super >:> Sub`), so any solid downward
  path establishes `Sub <:< Super` by transitivity.
- **Dotted downward arrow (`Super -.-> Sub`)**: subtyping goal `Sub <:< Super` to be inspected / reduced.
- **Arrow label (`1`..`14`)**: invocation serial number in `step`.
- Comparing both `apply` return types `x.Only` at `z: TypeSub[xNext.Only]` substitutes `z` on both sides, so
  `z.Only <:< z.Only` holds by reflexivity at node `z.Only`.

```mermaid
flowchart TD
    %% Core Ghelli-Pierce spine (Only / ExpandingBound / Negate2)
    neg2X["Negate2[x.Only]"]
    expBound["ExpandingBound"]
    xOnly["x.Only"]
    neg2XNext["Negate2[xNext.Only]"]
    xNextOnly["xNext.Only"]
    zOnly["z.Only"]

    neg2X -.->|"1"| xOnly
    expBound -->|"2"| xOnly
    neg2X -.->|"3"| expBound
    xOnly -->|"7"| xNextOnly
    neg2XNext -.->|"13"| xNextOnly
    xNextOnly -->|"14"| zOnly

    %% Outer In bounds (ExpandingBound vs Negate2[x.Only])
    lhsIn["lhs.In"]
    rhsIn["rhs.In"]
    tsAny["TypeSub[Any]"]
    tsX["TypeSub[x.Only]"]

    lhsIn -->|"4"| tsAny
    rhsIn -->|"5"| tsX
    tsAny -->|"6"| tsX

    %% Covariant apply(xNext) result goal
    nRhsTyp["Negate[xNext.Only]"]
    nLhsTyp["Negate[Negate2[xNext.Only]]"]

    nRhsTyp -.->|"8"| nLhsTyp

    %% Inner In bounds (Negate[Negate2[xNext.Only]] vs Negate[xNext.Only])
    nLhsIn["nLhs.In"]
    nRhsIn["nRhs.In"]
    tsNeg2XNext["TypeSub[Negate2[xNext.Only]]"]
    tsXNext["TypeSub[xNext.Only]"]

    nLhsIn -->|"9"| tsNeg2XNext
    nRhsIn -->|"10"| tsXNext
    nLhsIn -.->|"11"| tsXNext
    tsNeg2XNext -.->|"12"| tsXNext
```
