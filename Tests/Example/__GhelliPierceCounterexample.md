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
at `z: TypeSub[xNext.Only]` substitutes `z` on both sides (`z.Only <:< z.Only`), requiring no search step.

```mermaid
flowchart TD
    neg2X["Negate2[x.Only]"]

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

    nRhsTyp["Negate[xNext.Only]"]

    subgraph nLhsTyp["Negate[Negate2[xNext.Only]]"]
        nLhsIn["nLhs.In"]
    end

    tsNeg2XNext["TypeSub[Negate2[xNext.Only]]"]
    tsXNext["TypeSub[xNext.Only]"]

    neg2X -.->|"1"| xOnly
    expBound -->|"2"| xOnly
    neg2X -.->|"3"| expBound
    lhsIn -->|"4"| tsAny
    tsAny -->|"5"| tsX
    nRhsTyp -.->|"6"| nLhsTyp
    nLhsIn -->|"7"| tsNeg2XNext
    nLhsIn -.->|"8"| tsXNext
    tsNeg2XNext -.->|"9"| tsXNext
    neg2XNext -.->|"10"| xNextOnly

    classDef leftNode fill:#dbeafe,stroke:#2563eb,color:#1e3a8a
    classDef rightNode fill:#fef3c7,stroke:#d97706,color:#78350f

    class xOnly,lhsIn,tsAny,nLhsIn,tsNeg2XNext,neg2XNext leftNode
    class neg2X,xNextOnly,nRhsTyp,tsXNext rightNode

    style expBound fill:#eff6ff,stroke:#2563eb,color:#1e3a8a
    style tsExpBound fill:#eff6ff,stroke:#2563eb,color:#1e3a8a
    style nLhsTyp fill:#eff6ff,stroke:#2563eb,color:#1e3a8a

    style tsX fill:#fffbeb,stroke:#d97706,color:#78350f
```
