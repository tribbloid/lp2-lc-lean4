# Simplified Ghelli-Pierce Scala 3 Implication / Subtyping DAG

This diagram uses the conventions and color legend in
[__GhelliPierceCounterexample.md](./__GhelliPierceCounterexample.md#legend), with `(fails)` marking dashed goal arrows
whose subtyping checks fail in Scala 3.

Implication and subtyping DAG for `Elaborated` and `Elaborated.step` in
[__GhelliPierceSimplified2.scala](./__GhelliPierceSimplified2.scala), where every solid arrow (`<-->` or `<==>`) is
backed by a `summon` witness and both dashed failed subgoals (`<-.->`) are verified with `typeChecks(...) == false`.
In `Basic`, `Negate1[-T]` is defined as the transparent alias `AnyRef {}` (ignoring `T`), `Negate2[-T]` denotes
`AnyRef { type Apply[Y <: T] <: Negate1[Y] }`, `Negate3[-T]` denotes
`AnyRef { type Apply[X <: T] <: Negate1[Negate2[X]] }`, and `ExpandingBound` denotes `Negate3[Any]`.

Proving target 1 (`ExpandingBound <:< Negate2[ExpandingBound]`) unfolds `ExpandingBound = Negate3[Any]` and
`Negate2[-ExpandingBound]` as structural refinements. Step 2 checks the parent class (`ExpandingBound <:< AnyRef`).
Lookups 3 and 4 expose the `Apply` upper-bound type lambdas `[X <: Any] =>> Negate1[-Negate2[-X]]` and
`[Y <: ExpandingBound] =>> Negate1[-Y]`, which step 5 compares via higher-kinded type-lambda subtyping. Step 5 first
checks the parameter bounds contravariantly in step 6 (`ExpandingBound <:< Any`), then compares the bodies by
substituting `Y <: ExpandingBound` with the wider left-hand parameter `X <: Any` (step 7) rather than introducing a
fresh variable under `ExpandingBound` as in full F<:. This produces goal 8, `Negate1[-Negate2[-X]] <:< Negate1[-X]`.

When checking step 8, Scala 3 first inspects the contravariant type arguments of `Negate1` (type-argument arrows `(8)`)
and tries goal 9, `X <:< Negate2[-X]`. Because `Negate2[-X]` has parent `AnyRef` (step 10) while `X` only has upper
bound `Any` (step 7), promoting `X` yields `Any <:< AnyRef` (step 11), so goal 9 fails immediately without entering an
infinite loop. Because `Negate1[-T] = AnyRef {}` is a transparent type alias whose right-hand side discards `T`,
failing step 9 triggers alias-dealiasing fallback: step 12 expands the right-hand `Negate1[-X]` to `AnyRef`
(`AnyRef <:< Negate1[-X]`), and step 13 expands the left-hand `Negate1[-Negate2[-X]]` to `AnyRef`, closing step 8 and
proving target 1.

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
    subgraph expanding[" "]
        expandingTitle["ExpandingBound = Negate3[-Any]"]
        lhsApply["lhs.Apply"]
    end

    subgraph neg2Exp[" "]
        neg2ExpTitle["Negate2[-ExpandingBound]"]
        rhsApply["rhs.Apply"]
    end

    lhsLam["[X <: Any] =>> Negate1[-Negate2[-X]]"]
    rhsLam["[Y <: ExpandingBound] =>> Negate1[-Y]"]
    any["Any"]
    x["X"]
    neg2X["Negate2[-X]"]
    nLhsTyp["Negate1[-Negate2[-X]]"]
    nRhsTyp["Negate1[-X]"]
    anyRef["AnyRef {} = AnyRef"]

    %% Both markers preserve ELK routing. Edge styles show only the marker at the implication target.
    expanding e1@<-->|"1"| neg2Exp
    expanding e2@<-->|"2"| anyRef
    lhsApply e3@<==>|"3"| lhsLam
    rhsLam e4@<==>|"4"| rhsApply
    lhsLam e5@<-->|"5"| rhsLam
    expanding e6@<-->|"6"| any
    x e7@<==>|"7"| any
    nLhsTyp e8@<-->|"8"| nRhsTyp
    x e9@<-.->|"9 (fails)"| neg2X
    neg2X e10@<==>|"10"| anyRef
    any e11@<-.->|"11 (fails)"| anyRef
    nRhsTyp e12@<==>|"12"| anyRef
    nLhsTyp e13@<==>|"13"| anyRef
    nLhsTyp a8n@==o|"(8)"| neg2X
    nRhsTyp a8x@==o|"(8)"| x

    classDef clusterTitle fill:none,stroke:none
    classDef leftNode fill:#dbeafe
    classDef leftOuter fill:#eff6ff
    classDef rightNode fill:#fef3c7
    classDef rightOuter fill:#fffbeb
    classDef covArrow stroke:#16a34a,marker-start:none
    classDef covDownArrow stroke:#16a34a,marker-end:none
    classDef contraUpArrow stroke:#dc2626,marker-start:none
    classDef argArrow stroke:#d1d5db

    class expandingTitle,neg2ExpTitle clusterTitle
    class lhsApply,lhsLam,any,x,neg2X,nLhsTyp leftNode
    class expanding leftOuter
    class rhsApply,rhsLam,nRhsTyp,anyRef rightNode
    class neg2Exp rightOuter
    class e1,e2,e3,e5,e8,e13 covArrow
    class e4,e12 covDownArrow
    class e6,e7,e9,e10,e11 contraUpArrow
    class a8n,a8x argArrow
```
