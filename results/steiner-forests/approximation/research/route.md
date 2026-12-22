# Steiner Forest with prescribed demand pairs

Solid arrows show a construction or mathematical dependence. Dashed arrows mark a motivation, a failed inference or a revision prompted by review. The stages summarize overlapping lines of work.

```mermaid
flowchart TD
    subgraph S1["1 · What should be grouped?"]
        A["Choose groups and reprice<br/>the remaining demands"]
        B["A shared path upsets<br/>a proposed simplification"]
        C["Test every option against<br/>the same comparison forest"]
        D["Version 2 combines<br/>stopping and purchases"]
        A --> C
        A -.-> B
        C --> D
        B -.-> D
    end
    subgraph S2["2 · Limits of separate payments"]
        E["Study several contacts<br/>along a shared path"]
        F["A path can leave a block<br/>and return to it"]
        G["Count crossings and<br/>prove access separately"]
        H["Test a single mask<br/>on a last cut"]
        I["The one-mask rule falls<br/>short at two prices"]
        J["Combine path prices<br/>and joint label tests"]
        E -.-> F
        E -.-> H
        F -.-> G
        G --> J
        H --> I
        I -.-> J
    end
    subgraph S3["3 · One purchase, several tests"]
        K["Test purchases at a<br/>common price vector"]
        L["Use extra names to tell<br/>label pairs apart"]
        M["Rank-three tests spare an<br/>edge or pay earlier labels"]
        N["Balance price transfers<br/>using one maximum closure"]
        O["Joint cost bound with<br/>one fixed refund vector"]
        K --> L
        K --> N
        L --> M
        M --> O
        N --> O
    end
    subgraph S4["4 · Output and verification"]
        P["Batch purchases<br/>and print the LP"]
        Q["Sample one order<br/>or stop at each step"]
        R["Bound the time of<br/>both programs"]
        T["Replace all masks with<br/>a short cycle list"]
        U["Check the price tables<br/>and replay the Lean proofs"]
        T --> P
        T --> Q
        P --> R
        Q --> R
        R --> U
    end
    S1 --> S2
    S2 --> S3
    S3 --> S4
    classDef reuse fill:#dbeafe,stroke:#2563eb,color:#1e3a8a
    classDef candidate fill:#f3e8ff,stroke:#9333ea,color:#581c87
    classDef broken fill:#fee2e2,stroke:#dc2626,color:#991b1b
    classDef turn fill:#fff1cd,stroke:#bf8b24,color:#634300
    classDef verified fill:#dcfce7,stroke:#16a34a,color:#14532d
    class D,P,Q reuse
    class A,H,K,L,N candidate
    class B,F,I broken
    class C,E,G,J,M,T turn
    class U verified
```

## Evidence and limits

The [v2 research path](https://github.com/LamKappa/research-results/blob/77fa7772679fcedd2fc99e06db03e2ba60dafd66/results/steiner-forests/approximation/research/route.md) records the withdrawal of an argument for dropping a recursive option. The requirement to test all options on the same instance preceded the shared-path example. That example exposed a flaw in a particular simplification. Version 2 used one comparison forest for stopping and buying. This remains the starting point of [the joint estimate](../verification/theorems.md#prop-common).

A comparison with [Steiner tree rounding](https://arxiv.org/abs/2612.27841v1) prompted a closer look at shared paths. The team found that using two boundary edges need not give a path inside a block. The revised [capacity argument](../verification/theorems.md#lem-transport) separates proximity from access. An earlier design already tested several labels together. A simplified design used one mask. Comparing two prices exposed a limitation of that payment rule, so the team returned to joint tests, this time combining the last label with specific earlier labels.

The new [bounded-rank search](../verification/theorems.md#lem-lift) handles many original demands. The [common measurement](../verification/theorems.md#lem-guard) distinguishes actual pairs using extra names. Given a comparison forest, the proof fixes [one refund vector](../formal/RP/SF167/AutomaticRefund.lean#L60) independently of the prices, tables and eventual subset of orders. The public [closure calculation](../formal/RP/SF167/MinimalChoice.lean#L93) sees only the instance-derived table. The proof combines [the income estimates](../formal/RP/SF167/JoinedBudget.lean#L70) and evaluates the response against the [same fixed refunds](../formal/RP/SF167/ActualPanel.lean#L55).

During formalization of the bounded-rank search, the family of all realizable masks was replaced by a [finite list with exactly the same detection tests](../formal/RP/SF167/Saturation.lean#L49). The [deterministic result](../verification/theorems.md#thm-forest) compares to a generated LP. The [one-path result](../verification/theorems.md#thm-random) bounds the mean against the integer optimum. See the [program statement](../formal/RP/SF167/SyncFinal.lean#L71) and [verification record](../verification.md).

The descriptions of discarded approaches come from the team's development records. The links identify the retained results. The [contribution statement](../AI.md) describes attribution and review scope.
