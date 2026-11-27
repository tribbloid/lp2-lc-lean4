# Ghelli-Pierce `step` Implication / Subtyping DAG

## Legend

```mermaid
flowchart TD
    subgraph legNodes["Node Shapes, Variance, and Search Colors"]
        legLeftType["Left-side standalone type X[+Y] / X[-Y]"]

        subgraph legLeftOuter["Left-side outer type T1"]
            legLeftInner["Enclosed inner dependent type t.M (t: T1)"]
        end

        legRightType["Right-side standalone type X[+Y] / X[-Y]"]

        subgraph legRightOuter["Right-side outer type T1"]
            legRightInner["Enclosed inner dependent type t.M (t: T1)"]
        end

        legEclass["t1(t2).type = ExpandedType (merged e-class; +/- = argument variance)"]
    end

    subgraph legArrows["Downward Subtyping Arrows (n = invocation serial number)"]
        legCovProvenSub["Subtype: proven, covariant position (up on left / down on right)"]
        legCovGoalSub["Subtype: goal, covariant position (up on left / down on right)"]
        legContraProvenSub["Subtype: proven, contravariant position (down on left / up on right)"]
        legContraGoalSub["Subtype: goal, contravariant position (down on left / up on right)"]

        legCovProvenSup["Supertype"] -->|"n"| legCovProvenSub
        legCovGoalSup["Supertype"] -.->|"n"| legCovGoalSub
        legContraProvenSup["Supertype"] -->|"n"| legContraProvenSub
        legContraGoalSup["Supertype"] -.->|"n"| legContraGoalSub
    end

    classDef leftNode fill:#dbeafe
    classDef leftOuter fill:#eff6ff
    classDef rightNode fill:#fef3c7
    classDef rightOuter fill:#fffbeb

    class legLeftType,legLeftInner leftNode
    class legLeftOuter leftOuter
    class legRightType,legRightInner rightNode
    class legRightOuter rightOuter

    linkStyle 0,1 stroke:#16a34a
    linkStyle 2,3 stroke:#dc2626
```

Implication and subtyping DAG for `Elaborated.step(x: TypeSub[ExpandingBound]): TypeSub[x.Only]` in
[__GhelliPierceCounterexample.scala](./__GhelliPierceCounterexample.scala). Here `lhs(xNext).type` and `rhs(xNext).type`
denote the dependent `apply(xNext)` result types of `lhs: ExpandingBound` and `rhs: Negate2[x.Only]`, merged into
e-class nodes with their equal expanded types (`Negate[-Negate2[-xNext.Only]]` and `Negate[-xNext.Only]`), and `+` / `-`
inside `X[+Y]` / `X[-Y]` marks argument variance. Comparing both `apply` return types `x.Only` at
`z: TypeSub[xNext.Only]` substitutes `z` on both sides (`z.Only <:< z.Only`), requiring no search step.

```mermaid
flowchart TD
    subgraph neg2X["Negate2[-x.Only]"]
        nRhsTyp["rhs(xNext).type = Negate[-xNext.Only]"]
    end

    subgraph expBound["ExpandingBound"]
        lhsIn["lhs.In"]
        subgraph nLhsTyp["lhs(xNext).type = Negate[-Negate2[-xNext.Only]]"]
            nLhsIn["nLhs.In"]
        end
    end

    subgraph tsExpBound["TypeSub[+ExpandingBound]"]
        xOnly["x.Only"]
    end

    tsAny["TypeSub[+Any]"]
    neg2XNext["Negate2[-xNext.Only]"]

    subgraph tsX["TypeSub[+x.Only]"]
        xNextOnly["xNext.Only"]
    end

    tsNeg2XNext["TypeSub[+Negate2[-xNext.Only]]"]

    subgraph tsXNext["TypeSub[+xNext.Only]"]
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

    classDef leftNode fill:#dbeafe
    classDef leftOuter fill:#eff6ff
    classDef leftNested fill:#e0f2fe
    classDef rightNode fill:#fef3c7
    classDef rightOuter fill:#fffbeb

    class xOnly,lhsIn,tsAny,xNextOnly,nLhsIn,tsNeg2XNext,wOnly,neg2XNext leftNode
    class expBound,tsExpBound,tsX,tsXNext leftOuter
    class nLhsTyp leftNested
    class nRhsTyp rightNode
    class neg2X rightOuter

    linkStyle 0,1,2,5,9,10,11 stroke:#16a34a
    linkStyle 3,4,6,7,8 stroke:#dc2626
```
