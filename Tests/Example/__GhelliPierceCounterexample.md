# Ghelli-Pierce `step` Implication / Subtyping DAG

## Legend

- Each subtyping arrow points from the more specific type to the more general type.
- Each type entry represents an e-class of equivalent DOT calculus terms. Use `=` only between equivalent forms
  within an entry.
- A type-argument arrow `==o` is not an implication; it links a type to an argument it directly contains, with the
  circle at the argument. It is light grey and appears when a search step compares that argument. The parenthesized
  number marks the triggering subgoal.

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

    subgraph legArgs["Type-Argument Arrows"]
        legArgOuter["X[+Y] / X[-Y]"] legArg@==o|"(n)"| legArgInner["Argument Y"]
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

Implication and subtyping DAG for `Elaborated.step[T0 <: ExpandingBound](x0: Sub[T0]): Sub[x0.Peer]` in
[__GhelliPierceCounterexample.scala](./__GhelliPierceCounterexample.scala). The schematic `.type` entries denote singleton
types of the application results. Their upper bounds are the declared return types `Negate1[-Negate2[-x1.Peer]]`
and `Negate1[-x1.Peer]`, which goal 9 compares. Goal 9 also directly compares the `Negate1` arguments
contravariantly, giving goal 10, `x1.Peer <:< Negate2[x1.Peer]`. The `+` / `-` inside `X[+Y]` / `X[-Y]` marks
argument variance. Steps 11 and 12 expose the inherited lower bounds of `nLhs.In` and `nRhs.In`. Goal 13 compares
the two standalone bounds contravariantly, checking `Sub[x1.Peer] <:< Sub[Negate2[x1.Peer]]`.
Comparing both `apply` return types `x.Peer` at `z: Sub[x1.Peer]` substitutes `z` on both sides
(`z.Peer <:< z.Peer`), requiring no search step. Steps 1–13 are numbered in `Elaborated.step`.
Type-argument arrows are numbered by the comparisons that trigger them (goals 6, 9, and 13). Goal 10 follows both
directly from goal 9 and from the expanded `Sub` comparison in goal 13. Goal 14 retries goal 10 by following
the upper bound `x1.Peer <:< x0.Peer` from `x1: Sub[x0.Peer]`. This repeats the search with `x1` as the new
argument and `x0.Peer` as its `T0`.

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
    subgraph neg2X["Negate2[-x0.Peer]"]
        rhsIn["rhs.In"]
        rhsResult["rhs(x1).type"]
    end

    subgraph nRhsTyp[" "]
        nRhsTypTitle["Negate1[-x1.Peer]"]
        nRhsIn["nRhs.In"]
    end

    subgraph expBound[" "]
        expBoundTitle["T0"]
        lhsIn["lhs.In"]
        lhsResult["lhs(x1).type"]
    end

    subgraph nLhsTyp[" "]
        nLhsTypTitle["Negate1[-Negate2[-x1.Peer]]"]
        nLhsIn["nLhs.In"]
    end

    subgraph tsExpBound[" "]
        tsExpBoundTitle["Sub[+T0]"]
        xPeer["x0.Peer"]
    end

    tsAny["Sub[+Any]"]
    any["Any"]
    neg2XNext["Negate2[-x1.Peer]"]

    subgraph tsX[" "]
        tsXTitle["Sub[+x0.Peer]"]
        x1Peer["x1.Peer"]
    end

    tsNeg2XNext["Sub[+Negate2[-x1.Peer]]"]
    tsXNext["Sub[+x1.Peer]"]

    %% Both markers preserve ELK routing. Edge styles show only the marker at the implication target.
    xPeer e1@<-.->|"1"| neg2X
    xPeer e2@<==>|"2"| expBound
    expBound e3@<-.->|"3"| neg2X
    lhsIn e4@<==>|"4"| tsAny
    rhsIn e5@<==>|"5"| tsX
    tsAny e6@<-->|"6"| tsX
    any e6Any@<-->|"6"| xPeer
    lhsResult e7@<==>|"7"| nLhsTyp
    rhsResult e8@<==>|"8"| nRhsTyp
    nLhsTyp e9@<-.->|"9"| nRhsTyp
    neg2XNext e10@<-.->|"10,14 (loop)"| x1Peer
    nLhsIn e11@<==>|"11"| tsNeg2XNext
    nRhsIn e12@<==>|"12"| tsXNext
    tsNeg2XNext e13@<-.->|"13"| tsXNext
    xPeer e14@<==>|"14 (bound)"| x1Peer
    tsX a6@==o|"(6)"| xPeer
    %% List Any first for ELK so both red step-6 arrows run downward.
    any a6Any@o==o|"(6)"| tsAny
    nLhsTyp a9n@==o|"(9)"| neg2XNext
    nRhsTyp a9x@==o|"(9)"| x1Peer
    tsXNext a13x@==o|"(13)"| x1Peer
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
    class xPeer,lhsIn,lhsResult,tsAny,any,x1Peer,nLhsIn,tsNeg2XNext,neg2XNext leftNode
    class expBound,nLhsTyp,tsExpBound,tsX leftOuter
    class rhsIn,rhsResult,nRhsIn,tsXNext rightNode
    class neg2X,nRhsTyp rightOuter
    class e1,e2,e3,e7,e8,e9 covArrow
    class e4,e5,e6,e6Any,e10,e11,e12,e13,e14 contraArrow
    class a6,a6Any,a9n,a9x,a13x,a13n argArrow
    class a6Any hideEnd
```

## Simplified full F<: search

Each arrow number matches a numbered comment in `Step` in
[__GhelliPierceSimplified.scala](./__GhelliPierceSimplified.scala).
In full F<:, `Negate1[T]` denotes `∀(X <: T). X`, `Negate2[T]` denotes `∀(Y <: T). Negate1[Y]`, and
`ExpandingBound` denotes `∀(X <: Top). Negate1[Negate2[X]]`. The `Apply` entries name the quantifier bodies
at a shared type argument.

Goal 1 starts with `T0 = ExpandingBound` at the seed. At later iterations, following the upper-bound chain
(2) promotes the left side to `ExpandingBound` in goal 3. Lookup 4 exposes the right-hand quantifier bound
`rhs.In >: T0`. Check 5 compares `T0` with the lower bound `Any` of the `In` member of `ExpandingBound`, giving
`T0 <: Any`, the Scala form of `T0 <: Top`. Step 6 introduces a fresh `T1 <: T0`. Under that assumption,
goal 7 compares `NLhs = lhs.Apply[T1]` with `NRhs = rhs.Apply[T1]` covariantly. Because `lhs: T0`, `NLhs`
resolves through the upper bound of `T0` to the `Apply` alias of `ExpandingBound`. Lookups 8 and 9 expose the two
`Negate1` bounds `nLhs.In >: Negate2[T1]` and `nRhs.In >: T1`, whose contravariant comparison gives goal 10,
`T1 <: Negate2[T1]`. Their body comparison is the reflexive `Z <: Z` under a fresh `Z <: T1`.

Goal 10 repeats goal 1 with `T1` in place of `T0`. The next promotion follows
`T1 <: T0 <: ExpandingBound`, and each iteration adds a fresh variable to the upper-bound chain. The first
two fresh variables appear as `x0.T1` and `x1.T1` in the `Step` instances.

```mermaid
---
config:
  layout: elk
  elk:
    lineHops: false
  flowchart:
    wrappingWidth: 230
  themeCSS: >-
    marker[id*=pointStart] .arrowMarkerPath, marker[id*=pointEnd] .arrowMarkerPath,
    marker[id*=circleEnd] .arrowMarkerPath
    { fill: context-stroke; stroke: context-stroke; }
---
flowchart BT
    subgraph t0[" "]
        t0Title["T0"]

        subgraph nLhsTyp[" "]
            nLhsTypTitle["NLhs = lhs.Apply[T1] =<br/>Negate1[-Negate2[-T1]]"]
            nLhsIn["nLhs.In"]
        end
    end

    subgraph neg2T0[" "]
        neg2T0Title["Negate2[-T0]"]
        rhsIn["rhs.In"]

        subgraph nRhsTyp[" "]
            nRhsTypTitle["NRhs = rhs.Apply[T1] =<br/>Negate1[-T1]"]
            nRhsIn["nRhs.In"]
        end
    end

    expanding["ExpandingBound"]
    any["Any"]
    t1["T1"]
    neg2T1["Negate2[-T1]"]

    t0 e1@<-.->|"1"| neg2T0
    t0 e2@<==>|"2"| expanding
    expanding e3@<-.->|"3"| neg2T0
    rhsIn e4@<==>|"4"| t0
    any e5@<-->|"5"| t0
    t0 e6@<==>|"6"| t1
    nLhsTyp e7@<-.->|"7"| nRhsTyp
    nLhsIn e8@<==>|"8"| neg2T1
    nRhsIn e9@<==>|"9"| t1
    neg2T1 e10@<-.->|"10 (loop)"| t1
    nLhsTyp a7n@==o|"(7)"| neg2T1
    nRhsTyp a7x@==o|"(7)"| t1

    classDef clusterTitle fill:none,stroke:none
    classDef leftNode fill:#dbeafe
    classDef leftOuter fill:#eff6ff
    classDef rightNode fill:#fef3c7
    classDef rightOuter fill:#fffbeb
    classDef covArrow stroke:#16a34a,marker-start:none
    classDef contraArrow stroke:#dc2626,marker-end:none
    classDef argArrow stroke:#d1d5db

    class t0Title,nLhsTypTitle,neg2T0Title,nRhsTypTitle clusterTitle
    class expanding,any,t1,neg2T1,nLhsIn leftNode
    class t0,nLhsTyp leftOuter
    class rhsIn,nRhsIn rightNode
    class neg2T0,nRhsTyp rightOuter
    class e1,e2,e3,e7 covArrow
    class e4,e5,e6,e8,e9,e10 contraArrow
    class a7n,a7x argArrow
```
