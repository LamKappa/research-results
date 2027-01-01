# Steiner Tree research path

```mermaid
flowchart TD
    subgraph S1["1 · k-Sum-of-Steiner search"]
        A["Static harmonic potential"]
        B["No improving first move"]
        C["Endpoint moves and<br/>one-time rebates"]
        A -->|one instance| B
        B -.->|new approach| C
    end

    subgraph S2["2 · Steiner Tree target below ln 4"]
        D["Rebates track current loads"]
        E["Joint selection of windows"]
        F["Prepublication<br/>1.385 candidate"]
        E --> F
        D --> F
    end

    subgraph S3["3 · Verification and repair"]
        G["Shift to Lean verification"]
        H["First-edge load<br/>undercounted"]
        I["Guards and split credit"]
        J["New window certificate<br/>and tail bound"]
        K["New retargeting step"]
        G -.->|star path check| H
        H -->|revised prices| I
        I --> K
        I --> J
    end

    subgraph S4["4 · Same output"]
        L["Forest LP<br/>and depth cuts"]
        M["Bounded record<br/>replacements"]
        N["Forest<br/>four-tape<br/>library"]
        O["Partition LP guarantee"]
        P["Polynomial bit time"]
        Q["Lean-verified 1.385 bound<br/>in public v1"]
        N --> P
        M -->|enumeration| P
        M -->|exchange| O
        L --> O
        P --> Q
        O --> Q
    end

    C --> D
    C --> E
    F -.-> G
    D -->|load updates retained| I
    K --> M
    J -->|insertion bound| O

    classDef reuse fill:#dbeafe,stroke:#2563eb,color:#1e3a8a
    classDef turn fill:#fff1cd,stroke:#bf8b24,color:#634300
    classDef broken fill:#fee2e2,stroke:#dc2626,color:#991b1b
    classDef verified fill:#dcfce7,stroke:#16a34a,color:#14532d
    classDef candidate fill:#f3e8ff,stroke:#9333ea,color:#581c87
    class C,L,N reuse
    class G turn
    class H broken
    class Q verified
    class F candidate
```

Solid arrows show progress or technical dependencies. Dotted arrows mark a change of approach or feedback from verification. Parallel branches carry no timing claim. Team records document the early search and the prepublication error. The links locate the corresponding steps in the released proof.

**From k-Sum-of-Steiner to Steiner Tree.** In one example no allowed move from the initial terminal tree lowered the static harmonic potential. We explored [moving an endpoint of a surviving link](https://github.com/LamKappa/research-results/blob/dd4a88a081edc876e56415346d689b4650221f88/results/steiner-tree/approximation/paper.tex#L220) and granting a rebate at purchase. The first deletion of a protected link canceled the entire rebate. In the Steiner Tree candidate we recomputed active rebates as other users left and [combined local choices in windows on one tree](https://github.com/LamKappa/research-results/blob/dd4a88a081edc876e56415346d689b4650221f88/results/steiner-tree/approximation/paper.tex#L1337).

**Verification feedback.** The candidate passed its arithmetic check. We then turned to Lean verification. Tracing the actual paths exposed an omission shared by the candidate and its checker. In the star move, changing $zu$ to $yu$ increases the receiving child edge’s load from $k+1$ to $k+2$. For an edge of cost $p$, the missing charge was $p/(k+2)$. This invalidated the candidate’s savings calculation. [Equation (19)](https://github.com/LamKappa/research-results/blob/dd4a88a081edc876e56415346d689b4650221f88/results/steiner-tree/approximation/paper.tex#L1087) includes it.

**Repair.** We kept dynamic rebates and joint window selection. We added guards to protect minimum loads and [split credit](https://github.com/LamKappa/research-results/blob/dd4a88a081edc876e56415346d689b4650221f88/results/steiner-tree/approximation/paper.tex#L727) between keys $A$ and $C$. We rebuilt the window certificate for the revised prices and [bounded the loss beyond twelve levels](https://github.com/LamKappa/research-results/blob/dd4a88a081edc876e56415346d689b4650221f88/results/steiner-tree/approximation/paper.tex#L1284). When $A$ is the only requested key and carries positive credit, we now [retarget a surviving link](https://github.com/LamKappa/research-results/blob/dd4a88a081edc876e56415346d689b4650221f88/results/steiner-tree/approximation/paper.tex#L944) between restorations and slides. We proved the revised exchange requires only [a bounded number of record replacements](https://github.com/LamKappa/research-results/blob/dd4a88a081edc876e56415346d689b4650221f88/results/steiner-tree/approximation/paper.tex#L976), all within the search neighborhood.

**Final proof.** The [published forest work](https://github.com/LamKappa/research-results/tree/steiner-forests/paper/v2/results/steiner-forests/paper) supplied the [partition analysis and height reduction](../README.md#dependencies) as well as the four-tape conversion. The [LP comparison at termination](https://github.com/LamKappa/research-results/blob/dd4a88a081edc876e56415346d689b4650221f88/results/steiner-tree/approximation/paper.tex#L483) and the [bit bound](../formal/ST/Addendum/Binary.lean#L65) apply to [the same returned tree](../formal/ST/Addendum/Readback.lean#L48). The [first public release on 14 December 2026](https://github.com/LamKappa/research-results/releases/tag/steiner-tree/approximation/v1) already contained the repair.

[AI research candidate and verification scope](../verification.md) · [CC BY 4.0](../LICENSE.md)
