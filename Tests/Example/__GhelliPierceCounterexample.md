# Ghelli-Pierce `step` Implication / Subtyping DAG

## Legend

```mermaid
flowchart TD
    subgraph legNodes["Node Shapes and Search Colors"]
        legLeftType["Left-side standalone type"]

        subgraph legLeftOuter["Left-side outer type T1"]
            legLeftInner["Enclosed inner dependent type t.M (t: T1)"]
        end

        legRightType["Right-side standalone type"]

        subgraph legRightOuter["Right-side outer type T1"]
            legRightInner["Enclosed inner dependent type t.M (t: T1)"]
        end
    end

    subgraph legArrows["Downward Subtyping Arrows (n = invocation serial number)"]
        legProvenSup["Supertype"] -->|"n"| legProvenSub["Subtype (proven subtyping)"]
        legGoalSup["Supertype"] -.->|"n"| legGoalSub["Subtype (goal to inspect)"]
    end

    classDef leftNode fill:#dbeafe,stroke:#2563eb,color:#1e3a8a
    classDef rightNode fill:#fef3c7,stroke:#d97706,color:#78350f
    classDef neutralNode fill:#f8fafc,stroke:#64748b,color:#0f172a

    class legLeftType,legLeftInner leftNode
    class legRightType,legRightInner rightNode
    class legProvenSup,legProvenSub,legGoalSup,legGoalSub neutralNode

    style legLeftOuter fill:#eff6ff,stroke:#2563eb,color:#1e3a8a
    style legRightOuter fill:#fffbeb,stroke:#d97706,color:#78350f
    style legNodes fill:#f8fafc,stroke:#64748b,color:#0f172a
    style legArrows fill:#f8fafc,stroke:#64748b,color:#0f172a
```

Implication and subtyping DAG for `Elaborated.step(x: TypeSub[ExpandingBound]): TypeSub[x.Only]` in
[__GhelliPierceCounterexample.scala](./__GhelliPierceCounterexample.scala). Comparing both `apply` return types `x.Only`
at `z: TypeSub[xNext.Only]` substitutes `z` on both sides, so `z.Only <:< z.Only` holds by reflexivity at node `z.Only`.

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

    classDef leftNode fill:#dbeafe,stroke:#2563eb,color:#1e3a8a
    classDef rightNode fill:#fef3c7,stroke:#d97706,color:#78350f

    class xOnly,lhsIn,tsAny,nLhsIn,tsNeg2XNext,neg2XNext leftNode
    class rhsIn,xNextOnly,nRhsIn,zOnly rightNode

    style expBound fill:#eff6ff,stroke:#2563eb,color:#1e3a8a
    style tsExpBound fill:#eff6ff,stroke:#2563eb,color:#1e3a8a
    style nLhsTyp fill:#eff6ff,stroke:#2563eb,color:#1e3a8a

    style neg2X fill:#fffbeb,stroke:#d97706,color:#78350f
    style tsX fill:#fffbeb,stroke:#d97706,color:#78350f
    style nRhsTyp fill:#fffbeb,stroke:#d97706,color:#78350f
    style tsXNext fill:#fffbeb,stroke:#d97706,color:#78350f
```
