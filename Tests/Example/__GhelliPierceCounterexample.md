# Ghelli-Pierce `step` Implication / Subtyping DAG

## Legend

- Each arrow must point in the direction of the logical implication it represents.
- Each type entry represents an e-class of equivalent DOT calculus terms. Use `=` only between equivalent forms
  within an entry.

```mermaid
---
config:
  layout: elk
  themeCSS: "marker[id*=pointStart] .arrowMarkerPath { fill: context-stroke; }"
---
flowchart BT
    subgraph legNodes["Node Shapes, Variance, and Search Colors"]
        legLeftType["Left-side standalone type X[+Y] / X[-Y]"]

        subgraph legLeftOuter["Left-side outer type T1"]
            legLeftInner["Enclosed inner dependent type t.M (t: T1)"]
        end

        legRightType["Right-side standalone type X[+Y] / X[-Y]"]

        subgraph legRightOuter["Right-side outer type T1"]
            legRightInner["Enclosed inner dependent type t.M (t: T1)"]
        end

        legEclass["TransparentAlias[A] = ExpandedType[A] (merged e-class; +/- = argument variance)"]
    end

    subgraph legArrows["Subtyping Arrows (n = search step number)"]
        legCovProvenSub["Subtype: proven, covariant position (up on left / down on right)"]
        legCovGoalSub["Subtype: goal, covariant position (up on left / down on right)"]
        legContraProvenSub["Subtype: proven, contravariant position (down on left / up on right)"]
        legContraGoalSub["Subtype: goal, contravariant position (down on left / up on right)"]

        legCovProvenSub legCovProven@<-->|"n"| legCovProvenSup["Supertype"]
        legCovGoalSub legCovGoal@<-.->|"n"| legCovGoalSup["Supertype"]
        legContraProvenSup["Supertype"] legContraProven@-->|"n"| legContraProvenSub
        legContraGoalSup["Supertype"] legContraGoal@-.->|"n"| legContraGoalSub
    end

    classDef leftNode fill:#dbeafe
    classDef leftOuter fill:#eff6ff
    classDef rightNode fill:#fef3c7
    classDef rightOuter fill:#fffbeb
    classDef covArrow stroke:#16a34a,marker-end:none
    classDef contraArrow stroke:#dc2626

    class legLeftType,legLeftInner leftNode
    class legLeftOuter leftOuter
    class legRightType,legRightInner rightNode
    class legRightOuter rightOuter
    class legCovProven,legCovGoal covArrow
    class legContraProven,legContraGoal contraArrow
```

Implication and subtyping DAG for `Elaborated.step(x: TypeSub[ExpandingBound]): TypeSub[x.Only]` in
[__GhelliPierceCounterexample.scala](./__GhelliPierceCounterexample.scala). The schematic `.type` entries denote singleton
types of the application results. Their upper bounds are the declared return types `Negate[-Negate2[-xNext.Only]]`
and `Negate[-xNext.Only]`, which goal 9 compares. The `+` / `-` inside `X[+Y]` / `X[-Y]` marks argument variance.
Comparing both `apply` return types `x.Only` at `z: TypeSub[xNext.Only]` substitutes `z` on both sides
(`z.Only <:< z.Only`), requiring no search step.
Goal 12 compares the declared upper bounds of `Only`, giving goal 13, `xNext.Only <:< Negate2[xNext.Only]`.
Arrow numbers match the inline comments in `Elaborated.step`.

```mermaid
---
config:
  layout: elk
  elk:
    lineHops: false
  flowchart:
    wrappingWidth: 210
  themeCSS: "marker[id*=pointStart] .arrowMarkerPath { fill: context-stroke; }"
---
flowchart BT
    %% Plain-text titles take up space in the layout so edges can route around them.
    subgraph neg2X["Negate2[-x.Only]"]
        rhsIn["rhs.In"]
        rhsResult["rhs(xNext).type"]
        nRhsTyp["Negate[-xNext.Only]"]
    end

    subgraph expBound[" "]
        expBoundTitle["ExpandingBound"]
        lhsIn["lhs.In"]
        lhsResult["lhs(xNext).type"]
        subgraph nLhsTyp[" "]
            nLhsTypTitle["Negate[-Negate2[-xNext.Only]]"]
            nLhsIn["nLhs.In"]
        end
    end

    subgraph tsExpBound[" "]
        tsExpBoundTitle["TypeSub[+ExpandingBound]"]
        xOnly["x.Only"]
    end

    tsAny["TypeSub[+Any]"]
    neg2XNext["Negate2[-xNext.Only]"]

    subgraph tsX[" "]
        tsXTitle["TypeSub[+x.Only]"]
        xNextOnly["xNext.Only"]
    end

    tsNeg2XNext["TypeSub[+Negate2[-xNext.Only]]"]
    tsXNext["TypeSub[+xNext.Only]"]

    %% ELK lays out edges bottom-up. Green edges put the implication target first and draw only a start marker.
    xOnly e1@<-.->|"1"| neg2X
    xOnly e2@<-->|"2"| expBound
    expBound e3@<-.->|"3"| neg2X
    lhsIn e4@-->|"4"| tsAny
    rhsIn e5@-->|"5"| tsX
    tsAny e6@-->|"6"| tsX
    lhsResult e7@<-->|"7"| nLhsTyp
    rhsResult e8@<-->|"8"| nRhsTyp
    nLhsTyp e9@<-.->|"9"| nRhsTyp
    nLhsIn e10@-->|"10"| tsNeg2XNext
    nLhsIn e11@-.->|"11"| tsXNext
    tsNeg2XNext e12@-.->|"12"| tsXNext
    neg2XNext e13@-.->|"13"| xNextOnly

    classDef clusterTitle fill:none,stroke:none
    classDef leftNode fill:#dbeafe
    classDef leftOuter fill:#eff6ff
    classDef leftNested fill:#e0f2fe
    classDef rightNode fill:#fef3c7
    classDef rightOuter fill:#fffbeb
    classDef covArrow stroke:#16a34a,marker-end:none
    classDef contraArrow stroke:#dc2626

    class expBoundTitle,nLhsTypTitle,tsExpBoundTitle,tsXTitle clusterTitle
    class xOnly,lhsIn,lhsResult,tsAny,xNextOnly,nLhsIn,tsNeg2XNext,tsXNext,neg2XNext leftNode
    class expBound,tsExpBound,tsX leftOuter
    class nLhsTyp leftNested
    class rhsIn,rhsResult,nRhsTyp rightNode
    class neg2X rightOuter
    class e1,e2,e3,e7,e8,e9 covArrow
    class e4,e5,e6,e10,e11,e12,e13 contraArrow
```
