# Ghelli-Pierce `step` Implication / Subtyping DAG

## Legend

- Each subtyping arrow points from the more specific type to the more general type.
- Each type entry represents an e-class of equivalent DOT calculus terms. Use `=` only between equivalent forms
  within an entry.
- A type-argument arrow `==o` is not an implication; it links a type to an argument it directly contains, with the
  circle at the argument. It is drawn only when a search step compares that argument, and it is light grey, carrying
  `(n)`, the number of the subgoal that triggers the type-argument lookup.

```mermaid
---
config:
  layout: elk
  themeCSS: >-
    marker[id*=pointStart] .arrowMarkerPath, marker[id*=pointEnd] .arrowMarkerPath,
    marker[id*=circleEnd] .arrowMarkerPath
    { fill: context-stroke; stroke: context-stroke; }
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
        legCovProvenSub["Subtype: proven, covariant position"]
        legCovGoalSub["Subtype: goal, covariant position"]
        legContraProvenSub["Subtype: proven, contravariant position"]
        legContraGoalSub["Subtype: goal, contravariant position"]

        legCovProvenSub legCovProven@<-->|"n"| legCovProvenSup["Supertype"]
        legCovGoalSub legCovGoal@<-.->|"n"| legCovGoalSup["Supertype"]
        legContraProvenSup["Supertype"] legContraProven@<-->|"n"| legContraProvenSub
        legContraGoalSup["Supertype"] legContraGoal@<-.->|"n"| legContraGoalSub
    end

    subgraph legArgs["Type-Argument Arrows ((n) = subgoal number that triggers type-argument lookup)"]
        legArgOuter["X[+Y] / X[-Y] compared in search step n"] legArg@==o|"(n)"| legArgInner["Argument Y"]
    end

    %% Invisible links keep the legend sections in one column.
    legArgs ~~~ legArrows

    classDef leftNode fill:#dbeafe
    classDef leftOuter fill:#eff6ff
    classDef rightNode fill:#fef3c7
    classDef rightOuter fill:#fffbeb
    classDef covArrow stroke:#16a34a,marker-start:none
    classDef contraArrow stroke:#dc2626,marker-end:none
    classDef argArrow stroke:#d1d5db

    class legLeftType,legLeftInner leftNode
    class legLeftOuter leftOuter
    class legRightType,legRightInner rightNode
    class legRightOuter rightOuter
    class legCovProven,legCovGoal covArrow
    class legContraProven,legContraGoal contraArrow
    class legArg argArrow
```

Implication and subtyping DAG for `Elaborated.step[T0 <: ExpandingBound](x0: TypeSub[T0]): TypeSub[x0.Only]` in
[__GhelliPierceCounterexample.scala](./__GhelliPierceCounterexample.scala). The schematic `.type` entries denote singleton
types of the application results. Their upper bounds are the declared return types `Negate1[-Negate2[-x1.Only]]`
and `Negate1[-x1.Only]`, which goal 9 compares. Goal 9 also directly compares the `Negate1` arguments
contravariantly, giving goal 10, `x1.Only <:< Negate2[x1.Only]`. The `+` / `-` inside `X[+Y]` / `X[-Y]` marks
argument variance. Steps 11 and 12 expose the inherited lower bounds of `nLhs.In` and `nRhs.In`. Goal 13 compares
the two standalone bounds contravariantly, checking `TypeSub[x1.Only] <:< TypeSub[Negate2[x1.Only]]`.
Comparing both `apply` return types `x.Only` at `z: TypeSub[x1.Only]` substitutes `z` on both sides
(`z.Only <:< z.Only`), requiring no search step. Steps 1–13 are numbered in `Elaborated.step`.
Type-argument arrows are numbered by the comparisons that trigger them (goals 6, 9, and 13). Goal 10 follows both
directly from goal 9 and from the expanded `TypeSub` comparison in goal 13. Goal 14 retries goal 10 by following
the upper bound `x1.Only <:< x0.Only` from `x1: TypeSub[x0.Only]`. This repeats the search with `x1` as the new
argument and `x0.Only` as its `T0`.

```mermaid
---
config:
  layout: elk
  elk:
    lineHops: false
  flowchart:
    wrappingWidth: 210
  themeCSS: >-
    marker[id*=pointStart] .arrowMarkerPath, marker[id*=pointEnd]
    .arrowMarkerPath, marker[id*=circleStart] .arrowMarkerPath,
    marker[id*=circleEnd] .arrowMarkerPath { fill: context-stroke; stroke:
    context-stroke; }
id: 31676448-b3c0-47be-b1b3-46464ff34f3a
---
flowchart BT
    %% Plain-text titles take up space in the layout so edges can route around them.
    subgraph neg2X["Negate2[-x0.Only]"]
        rhsIn["rhs.In"]
        rhsResult["rhs(x1).type"]
    end

    subgraph nRhsTyp[" "]
        nRhsTypTitle["Negate1[-x1.Only]"]
        nRhsIn["nRhs.In"]
    end

    subgraph expBound[" "]
        expBoundTitle["T0"]
        lhsIn["lhs.In"]
        lhsResult["lhs(x1).type"]
    end

    subgraph nLhsTyp[" "]
        nLhsTypTitle["Negate1[-Negate2[-x1.Only]]"]
        nLhsIn["nLhs.In"]
    end

    subgraph tsExpBound[" "]
        tsExpBoundTitle["TypeSub[+T0]"]
        xOnly["x0.Only"]
    end

    tsAny["TypeSub[+Any]"]
    any["Any"]
    neg2XNext["Negate2[-x1.Only]"]

    subgraph tsX[" "]
        tsXTitle["TypeSub[+x0.Only]"]
        x1Only["x1.Only"]
    end

    tsNeg2XNext["TypeSub[+Negate2[-x1.Only]]"]
    tsXNext["TypeSub[+x1.Only]"]

    %% Both markers preserve ELK routing. Edge styles show only the marker at the implication target.
    xOnly e1@<-.->|"1"| neg2X
    xOnly e2@<==>|"2"| expBound
    expBound e3@<-.->|"3"| neg2X
    lhsIn e4@<==>|"4"| tsAny
    rhsIn e5@<==>|"5"| tsX
    tsAny e6@<-->|"6"| tsX
    any e6Any@<-->|"6"| xOnly
    lhsResult e7@<==>|"7"| nLhsTyp
    rhsResult e8@<==>|"8"| nRhsTyp
    nLhsTyp e9@<-.->|"9"| nRhsTyp
    neg2XNext e10@<-.->|"10,14 (loop)"| x1Only
    nLhsIn e11@<==>|"11"| tsNeg2XNext
    nRhsIn e12@<==>|"12"| tsXNext
    tsNeg2XNext e13@<-.->|"13"| tsXNext
    xOnly e14@<==>|"14 (bound)"| x1Only
    tsX a6@==o|"(6)"| xOnly
    %% List Any first for ELK so both red step-6 arrows run downward.
    any a6Any@o==o|"(6)"| tsAny
    nLhsTyp a9n@==o|"(9)"| neg2XNext
    nRhsTyp a9x@==o|"(9)"| x1Only
    tsXNext a13x@==o|"(13)"| x1Only
    tsNeg2XNext a13n@==o|"(13)"| neg2XNext

    classDef clusterTitle fill:none,stroke:none
    classDef hideEnd marker-end:none
    classDef leftNode fill:#dbeafe
    classDef leftOuter fill:#eff6ff
    classDef rightNode fill:#fef3c7
    classDef rightOuter fill:#fffbeb
    classDef covArrow stroke:#16a34a,marker-start:none
    classDef contraArrow stroke:#dc2626,marker-end:none
    classDef argArrow stroke:#d1d5db

    class expBoundTitle,nLhsTypTitle,nRhsTypTitle,tsExpBoundTitle,tsXTitle clusterTitle
    class xOnly,lhsIn,lhsResult,tsAny,any,x1Only,nLhsIn,tsNeg2XNext,neg2XNext leftNode
    class expBound,nLhsTyp,tsExpBound,tsX leftOuter
    class rhsIn,rhsResult,nRhsIn,tsXNext rightNode
    class neg2X,nRhsTyp rightOuter
    class e1,e2,e3,e7,e8,e9 covArrow
    class e4,e5,e6,e6Any,e10,e11,e12,e13,e14 contraArrow
    class a6,a6Any,a9n,a9x,a13x,a13n argArrow
    class a6Any hideEnd
```
