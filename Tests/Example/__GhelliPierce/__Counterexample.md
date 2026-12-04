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

Implication and subtyping DAG for `Elaborated.Step[T0 <: ExpandingBound]` in
[__GhelliPierceSimplified.scala](./__GhelliPierceSimplified.scala), where each solid arrow is backed by a `summon`
assertion. In full F<:, `Negate1[T]` denotes `∀(X <: T). Top`, `Negate2[T]` denotes `∀(Y <: T). Negate1[Y]`, and
`ExpandingBound` denotes `∀(X <: Top). Negate1[Negate2[X]]`.

Goal 1 starts with `T0 = ExpandingBound` at the seed (`x0`), and at later iterations follows the upper-bound chain
(2) to promote `T0` to `ExpandingBound` in goal 3. Lookups 4 and 5 expose the inherited lower bounds
`lhs.In >:> Any` and `rhs.In >:> T0` of the dependent `In` members, whose contravariant check gives step 6
(`T0 <:< Any`). Only after step 6 succeeds does step 7 introduce a fresh `T1 <:< T0`. Under `T1 <:< T0`, steps 8
and 9 expose the declared upper bounds `Negate1[-Negate2[-T1]]` and `Negate1[-T1]` of `lhs.Apply[T1]` and
`rhs.Apply[T1]`, which goal 10 compares covariantly. Lookups 11 and 12 expose the two `Negate1` lower bounds
`nLhs.In >:> Negate2[T1]` and `nRhs.In >:> T1`, whose contravariant comparison gives goal 13,
`T1 <:< Negate2[T1]` (also matching the contravariant `Negate1` argument comparison triggered by goal 10). The body
comparison of `Negate1` is the trivial `Top <: Top`, requiring no search step.
Steps 1–13 are numbered in `Elaborated.Step`, and type-argument arrows are numbered by the triggering subgoal (10).

Goal 13 repeats goal 1 with `T1` in place of `T0`. Following `T1 <:< T0` (step 7) and `T0 <:< ExpandingBound`
(step 2) expands the upper-bound chain indefinitely (`x3.T1 <: x2.T1 <: x1.T1 <: x0.T1 <: ExpandingBound`).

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
---
flowchart BT
    %% Plain-text titles take up space in the layout so edges can route around them.
    subgraph neg2T0[" "]
        neg2T0Title["Negate2[-T0]"]
        rhsIn["rhs.In"]
        rhsApply["rhs.Apply[T1]"]
    end

    subgraph nRhsTyp[" "]
        nRhsTypTitle["Negate1[-T1]"]
        nRhsIn["nRhs.In"]
    end

    subgraph expanding[" "]
        expandingTitle["ExpandingBound"]
        lhsIn["lhs.In"]
        lhsApply["lhs.Apply[T1]"]
    end

    subgraph nLhsTyp[" "]
        nLhsTypTitle["Negate1[-Negate2[-T1]]"]
        nLhsIn["nLhs.In"]
    end

    t0["T0"]
    any["Any"]
    t1["T1"]
    neg2T1["Negate2[-T1]"]

    %% Both markers preserve ELK routing. Edge styles show only the marker at the implication target.
    %% Invisible link keeps Negate2[-T0] above T1 so arrow 1 spans bottom-to-top.
    t1 ~~~ neg2T0
    t0 e1@<-.->|"1"| neg2T0
    t0 e2@<==>|"2"| expanding
    expanding e3@<-.->|"3"| neg2T0
    lhsIn e4@<==>|"4"| any
    t0 e5@<==>|"5"| rhsIn
    t0 e6@<-->|"6"| any
    t0 e7@<==>|"7"| t1
    lhsApply e8@<==>|"8"| nLhsTyp
    nRhsTyp e9@<==>|"9"| rhsApply
    nLhsTyp e10@<-.->|"10"| nRhsTyp
    nLhsIn e11@<==>|"11"| neg2T1
    nRhsIn e12@<==>|"12"| t1
    neg2T1 e13@<-.->|"13 (loop)"| t1
    nLhsTyp a10n@==o|"(10)"| neg2T1
    nRhsTyp a10x@==o|"(10)"| t1

    classDef clusterTitle fill:none,stroke:none
    classDef leftNode fill:#dbeafe
    classDef leftOuter fill:#eff6ff
    classDef rightNode fill:#fef3c7
    classDef rightOuter fill:#fffbeb
    classDef covArrow stroke:#16a34a,marker-start:none
    classDef covDownArrow stroke:#16a34a,marker-end:none
    classDef contraArrow stroke:#dc2626,marker-end:none
    classDef contraUpArrow stroke:#dc2626,marker-start:none
    classDef argArrow stroke:#d1d5db

    class expandingTitle,neg2T0Title,nLhsTypTitle,nRhsTypTitle clusterTitle
    class t0,any,t1,neg2T1,lhsIn,lhsApply,nLhsIn leftNode
    class expanding,nLhsTyp leftOuter
    class rhsIn,rhsApply,nRhsIn rightNode
    class neg2T0,nRhsTyp rightOuter
    class e1,e2,e3,e8,e10 covArrow
    class e9 covDownArrow
    class e4,e7,e11,e12,e13 contraArrow
    class e5,e6 contraUpArrow
    class a10n,a10x argArrow
```

## Simplified full F<: search with nominal `Negate1`

Implication and subtyping DAG for `Elaborated.Step[T0 <: ExpandingBound]` in
[__GhelliPierceSimplified2.scala](./__GhelliPierceSimplified2.scala), where each solid arrow is backed by a `summon`
assertion. Unlike [__GhelliPierceSimplified.scala](./__GhelliPierceSimplified.scala), `Negate1[-T]` is postulated as a
nominal contravariant trait modeling `∀(Z <: T). Top` without `In` members; `Negate2[-T]` denotes
`Negate1[T] { type Apply[Y <: T] <: Negate1[Y] }`, `Negate3[-T]` denotes
`Negate1[T] { type Apply[X <: T] <: Negate1[Negate2[X]] }`, and `ExpandingBound` equals `Negate3[Any]`. In Scala 3,
comparing `Apply` checks `Negate1[Negate2[X]] <:< Negate1[X]` under the wider LHS bound `X <: Any`, so the proving
target fails finitely at `Any <:< Negate1[X]`. The `typeChecks` assertion in `Elaborated` records that rejection.

Under full F<: bound narrowing, goal 1 starts with `T0 = ExpandingBound` at `x0` and follows `T0 <:< ExpandingBound`
(2) to produce goal 3 (`ExpandingBound <:< Negate2[T0]`). Steps 4 and 5 expose the `Negate1` base traits of
`ExpandingBound` and `Negate2[T0]`, whose contravariant comparison (6) checks `T0 <:< Any` in step 7 (also matching
the contravariant parameter-bound check between `lhs.Apply` and `rhs.Apply`). Step 8 introduces a fresh `T1 <:< T0`,
and steps 9 and 10 expose the declared upper bounds `Negate1[-Negate2[-T1]]` and `Negate1[-T1]` of `lhs.Apply[T1]` and
`rhs.Apply[T1]`, compared covariantly in goal 11. Contravariance of `trait Negate1[-T]` directly yields goal 12
(`T1 <:< Negate2[T1]`), repeating goal 1 with `T1` in place of `T0` and expanding the upper-bound chain
indefinitely (`x3.T1 <: x2.T1 <: x1.T1 <: x0.T1 <: ExpandingBound`).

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
---
flowchart BT
    %% Plain-text titles take up space in the layout so edges can route around them.
    subgraph neg2T0[" "]
        neg2T0Title["Negate2[-T0]"]
        rhsApply["rhs.Apply[T1]"]
    end

    subgraph expanding[" "]
        expandingTitle["ExpandingBound = Negate3[-Any]"]
        lhsApply["lhs.Apply[T1]"]
    end

    t0["T0"]
    neg1Any["Negate1[-Any]"]
    neg1T0["Negate1[-T0]"]
    any["Any"]
    t1["T1"]
    nLhsTyp["Negate1[-Negate2[-T1]]"]
    nRhsTyp["Negate1[-T1]"]
    neg2T1["Negate2[-T1]"]

    %% Both markers preserve ELK routing. Edge styles show only the marker at the implication target.
    %% Invisible link keeps Negate2[-T0] above T1 so arrow 1 spans bottom-to-top.
    t1 ~~~ neg2T0
    t0 e1@<-.->|"1"| neg2T0
    t0 e2@<==>|"2"| expanding
    expanding e3@<-.->|"3"| neg2T0
    expanding e4@<==>|"4"| neg1Any
    neg2T0 e5@<==>|"5"| neg1T0
    neg1Any e6@<-->|"6"| neg1T0
    t0 e7@<-->|"7"| any
    t0 e8@<==>|"8"| t1
    lhsApply e9@<==>|"9"| nLhsTyp
    nRhsTyp e10@<==>|"10"| rhsApply
    nLhsTyp e11@<-.->|"11"| nRhsTyp
    neg2T1 e12@<-.->|"12 (loop)"| t1
    neg1Any a6a@==o|"(6)"| any
    %% List T0 first for ELK so Negate1[-T0] stays above T0 while keeping the circle at T0.
    t0 a6t@o==o|"(6)"| neg1T0
    nLhsTyp a11n@==o|"(11)"| neg2T1
    nRhsTyp a11t@==o|"(11)"| t1

    classDef clusterTitle fill:none,stroke:none
    classDef hideEnd marker-end:none
    classDef leftNode fill:#dbeafe
    classDef leftOuter fill:#eff6ff
    classDef rightNode fill:#fef3c7
    classDef rightOuter fill:#fffbeb
    classDef covArrow stroke:#16a34a,marker-start:none
    classDef covDownArrow stroke:#16a34a,marker-end:none
    classDef contraArrow stroke:#dc2626,marker-end:none
    classDef contraUpArrow stroke:#dc2626,marker-start:none
    classDef argArrow stroke:#d1d5db

    class expandingTitle,neg2T0Title clusterTitle
    class t0,any,t1,neg2T1,neg1Any,lhsApply,nLhsTyp leftNode
    class expanding leftOuter
    class rhsApply,neg1T0,nRhsTyp rightNode
    class neg2T0 rightOuter
    class e1,e2,e3,e4,e5,e6,e9,e11 covArrow
    class e10 covDownArrow
    class e8,e12 contraArrow
    class e7 contraUpArrow
    class a6a,a6t,a11n,a11t argArrow
    class a6t hideEnd
```

## Simplified full F<: search with a bounded output type lambda

Implication and subtyping DAG for `Elaborated.Step[T0 <: F3[Any]]` in
[__GhelliPierceSimplified3.scala](./__GhelliPierceSimplified3.scala). The actual output argument of `G[T0]` is
`[X <: T0] =>> F[X]`. `FG` expands to `[X <: Any] =>> F[G[X]]`.

Goal 1 starts with `T0 = F3[Any]` at `x0`. Later iterations follow the upper-bound chain (2) to obtain goal 3.
Contravariance of the input of `G0` gives `T0 <:< Any` in step 4 and permits changing just that input in step 5.
Goal 6 compares the types at the same input `T0`, so covariance of `O` asks for the type-lambda comparison in goal 7.
The type-lambda bound check also uses `T0 <:< Any`.

The full F<: rule checks the bodies with a fresh `T1 <: T0` (8). Goal 9 compares `FG[T1]` with `F[T1]`, and the
contravariance of `F` gives goal 10, `T1 <:< G[T1]`. This repeats goal 1 with `T1` in place of `T0` and extends the
chain witnessed by `x1.T1 <: x0.T1 <: F3[Any]` at each iteration. Scala 3.10.1 checks the bodies under the left
binder `X <: Any`, where promotion leads to the failing goal `Any <:< G[X]`. The `typeChecks` assertions record
its finite rejection of the seed and goal 6.

```mermaid
---
config:
  layout: elk
  elk:
    lineHops: false
  flowchart:
    wrappingWidth: 210
  themeCSS: >-
    marker[id*=pointStart] .arrowMarkerPath, marker[id*=pointEnd] .arrowMarkerPath,
    marker[id*=circleStart] .arrowMarkerPath, marker[id*=circleEnd] .arrowMarkerPath
    { fill: context-stroke; stroke: context-stroke; }
---
flowchart BT
    t0["T0"]
    expanding["F3[-Any] = G0[-Any, +FG]"]
    sameInput["F3[-T0] = G0[-T0, +FG]"]
    gT0["G[-T0] = G0[-T0, +([X <: T0] =>> F[-X])]"]
    any["Any"]
    fg["FG = [X <: Any] =>> F[-G[-X]]"]
    fLambda["[X <: T0] =>> F[-X]"]
    t1["T1"]
    fgBody["FG[+T1] = F[-G[-T1]]"]
    fBody["F[-T1]"]
    gT1["G[-T1]"]

    %% Both markers preserve ELK routing. Edge styles keep the marker at the subtyping target.
    t1 ~~~ gT0
    t0 e1@<-.->|"1"| gT0
    t0 e2@<==>|"2"| expanding
    expanding e3@<-.->|"3"| gT0
    t0 e4@<-->|"4"| any
    expanding e5@<==>|"5"| sameInput
    sameInput e6@<-.->|"6"| gT0
    fg e7@<-.->|"7"| fLambda
    t0 e8@<==>|"8"| t1
    fgBody e9@<-.->|"9"| fBody
    gT1 e10@<-.->|"10 (loop)"| t1

    expanding a5a@==o|"(5)"| any
    t0 a5t@o==o|"(5)"| sameInput
    sameInput a6l@==o|"(6)"| fg
    gT0 a6r@==o|"(6)"| fLambda
    fgBody a9g@==o|"(9)"| gT1
    fBody a9t@==o|"(9)"| t1

    classDef leftNode fill:#dbeafe
    classDef rightNode fill:#fef3c7
    classDef covArrow stroke:#16a34a,marker-start:none
    classDef contraArrow stroke:#dc2626,marker-end:none
    classDef contraUpArrow stroke:#dc2626,marker-start:none
    classDef argArrow stroke:#d1d5db
    classDef hideEnd marker-end:none

    class t0,expanding,sameInput,any,fg,t1,fgBody,gT1 leftNode
    class gT0,fLambda,fBody rightNode
    class e1,e2,e3,e5,e6,e7,e9 covArrow
    class e8,e10 contraArrow
    class e4 contraUpArrow
    class a5a,a5t,a6l,a6r,a9g,a9t argArrow
    class a5t hideEnd
```
