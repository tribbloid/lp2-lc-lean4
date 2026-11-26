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

        legEclass["Simpler equal type = Expanded equal type (merged e-class)"]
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
    class legEclass,legProvenSup,legProvenSub,legGoalSup,legGoalSub neutralNode

    style legLeftOuter fill:#eff6ff,stroke:#2563eb,color:#1e3a8a
    style legRightOuter fill:#fffbeb,stroke:#d97706,color:#78350f
    style legNodes fill:#f8fafc,stroke:#64748b,color:#0f172a
    style legArrows fill:#f8fafc,stroke:#64748b,color:#0f172a
```

Implication and subtyping DAG for `Elaborated.step(x: TypeSub[ExpandingBound]): TypeSub[x.Only]` in
[__GhelliPierceCounterexample.scala](./__GhelliPierceCounterexample.scala). Here `lhs.Out(xNext)` and `rhs.Out(xNext)`
denote the dependent `apply(xNext)` return types of `lhs: ExpandingBound` and `rhs: Negate2[x.Only]`, merged into e-class
nodes with their equal expanded types (`Negate[Negate2[xNext.Only]]` and `Negate[xNext.Only]`). Comparing both `apply`
return types `x.Only` at `z: TypeSub[xNext.Only]` substitutes `z` on both sides (`z.Only <:< z.Only`), requiring no
search step.

```mermaid
flowchart TD
    subgraph neg2X["Negate2[x.Only]"]
        nRhsTyp["rhs.Out(xNext) = Negate[xNext.Only]"]
    end

    subgraph expBound["ExpandingBound"]
        lhsIn["lhs.In"]
        subgraph nLhsTyp["lhs.Out(xNext) = Negate[Negate2[xNext.Only]]"]
            nLhsIn["nLhs.In"]
        end
    end

    subgraph tsExpBound["TypeSub[ExpandingBound]"]
        xOnly["x.Only"]
    end

    tsAny["TypeSub[Any]"]
    neg2XNext["Negate2[xNext.Only]"]

    subgraph tsX["TypeSub[x.Only]"]
        xNextOnly["xNext.Only"]
    end

    tsNeg2XNext["TypeSub[Negate2[xNext.Only]]"]

    subgraph tsXNext["TypeSub[xNext.Only]"]
        wOnly["w.Only"]
    end

    neg2X -.->|"1"| xOnly
    expBound -->|"2"| xOnly
    neg2X -.->|"3"| expBound
    lhsIn -->|"4"| tsAny
    tsAny -->|"5"| tsX
    nRhsTyp -.->|"6"| nLhsTyp
    nLhsIn -->|"7"| tsNeg2XNext
    nLhsIn -.->|"8"| tsXNext
    tsNeg2XNext -.->|"9"| tsXNext
    neg2XNext -.->|"10"| wOnly
    xNextOnly -->|"11"| wOnly
    neg2XNext -.->|"12"| xNextOnly

    classDef leftNode fill:#dbeafe,stroke:#2563eb,color:#1e3a8a
    classDef rightNode fill:#fef3c7,stroke:#d97706,color:#78350f

    class xOnly,lhsIn,tsAny,nLhsIn,tsNeg2XNext,neg2XNext leftNode
    class nRhsTyp,xNextOnly,wOnly rightNode

    style expBound fill:#eff6ff,stroke:#2563eb,color:#1e3a8a
    style tsExpBound fill:#eff6ff,stroke:#2563eb,color:#1e3a8a
    style nLhsTyp fill:#e0f2fe,stroke:#2563eb,color:#1e3a8a

    style neg2X fill:#fffbeb,stroke:#d97706,color:#78350f
    style tsX fill:#fffbeb,stroke:#d97706,color:#78350f
    style tsXNext fill:#fffbeb,stroke:#d97706,color:#78350f
```
