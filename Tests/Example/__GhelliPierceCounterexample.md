# Ghelli-Pierce `step` Implication / Subtyping DAG

Implication and subtyping DAG for `Elaborated.step(x: TypeSub[ExpandingBound]): TypeSub[x.Only]` in
[__GhelliPierceCounterexample.scala](./__GhelliPierceCounterexample.scala):

- **Enclosed node (`t.M` inside `T1`)**: inner dependent type of a term `t: T1`.
- **Solid downward arrow (`Super --> Sub`)**: proven subtyping `Sub <:< Super` (`Super >:> Sub`), so any solid downward
  path establishes `Sub <:< Super` by transitivity.
- **Dotted downward arrow (`Super -.-> Sub`)**: subtyping goal `Sub <:< Super` to be inspected / reduced.
- **Arrow label (`1`..`14`)**: invocation serial number in `step`.
- Comparing both `apply` return types `x.Only` at `z: TypeSub[xNext.Only]` substitutes `z` on both sides, so
  `z.Only <:< z.Only` holds by reflexivity at node `z.Only`.

```mermaid
flowchart TD
    subgraph neg2X["Negate2[x.Only]"]
        rhsIn["rhs.In"]
    end

    subgraph expBound["ExpandingBound"]
        lhsIn["lhs.In"]
    end

    subgraph tsExpBound["TypeSub[ExpandingBound]"]
        xOnly["x.Only"]
    end

    tsAny["TypeSub[Any]"]
    neg2XNext["Negate2[xNext.Only]"]

    subgraph tsX["TypeSub[x.Only]"]
        xNextOnly["xNext.Only"]
    end

    subgraph nRhsTyp["Negate[xNext.Only]"]
        nRhsIn["nRhs.In"]
    end

    subgraph nLhsTyp["Negate[Negate2[xNext.Only]]"]
        nLhsIn["nLhs.In"]
    end

    tsNeg2XNext["TypeSub[Negate2[xNext.Only]]"]

    subgraph tsXNext["TypeSub[xNext.Only]"]
        zOnly["z.Only"]
    end

    neg2X -.->|"1"| xOnly
    expBound -->|"2"| xOnly
    neg2X -.->|"3"| expBound
    lhsIn -->|"4"| tsAny
    rhsIn -->|"5"| tsX
    tsAny -->|"6"| tsX
    xOnly -->|"7"| xNextOnly
    nRhsTyp -.->|"8"| nLhsTyp
    nLhsIn -->|"9"| tsNeg2XNext
    nRhsIn -->|"10"| tsXNext
    nLhsIn -.->|"11"| tsXNext
    tsNeg2XNext -.->|"12"| tsXNext
    neg2XNext -.->|"13"| xNextOnly
    xNextOnly -->|"14"| zOnly
```
