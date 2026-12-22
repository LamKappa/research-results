# Improving exchanges for prescribed-pair Steiner Forest

Solid arrows show which mathematical steps are used together. Dashed arrows record motivation or a change prompted by a limitation. The sequence summarizes the development. Several lines of work overlapped.

```mermaid
flowchart TD
    subgraph S1["1 · From a price to a move"]
        A["An added path can<br/>replace many old edges"]
        B["Price each proposed<br/>connection separately"]
        C["Separate prices miss<br/>joint deletions"]
        D["Compare the entire<br/>feasible union at once"]
        A -.-> B
        B --> C
        C -.-> D
    end
    subgraph S2["2 · The construction"]
        E["Terminal groups spread<br/>over distinct arms"]
        F["Expansion limits<br/>repeated visits"]
        G["Each nonroot terminal<br/>component needs d spokes"]
        H["Bound the total refund<br/>for one feasible support"]
        E --> F
        E --> G
        F --> H
        G --> H
    end
    subgraph S3["3 · Tests and proof revisions"]
        I["Test other cost rules<br/>and graph restrictions"]
        J["Fixed paths preserve<br/>the step budget"]
        K["Count charged components<br/>even without demands"]
        L["Without spokes, end pairs<br/>force the old chains"]
        M["One Lean statement<br/>binds both graphs"]
        I --> J
        I --> K
        I --> L
        J --> M
        K --> M
        L --> M
    end
    S1 --> S2
    S2 --> S3
    classDef reuse fill:#dbeafe,stroke:#2563eb,color:#1e3a8a
    classDef candidate fill:#f3e8ff,stroke:#9333ea,color:#581c87
    classDef broken fill:#fee2e2,stroke:#dc2626,color:#991b1b
    classDef turn fill:#fff1cd,stroke:#bf8b24,color:#634300
    classDef verified fill:#dcfce7,stroke:#16a34a,color:#14532d
    class A reuse
    class B,E candidate
    class C broken
    class D,L turn
    class M verified
```

## Evidence

[Groß et al.](https://doi.org/10.4230/LIPIcs.ITCS.2018.31) motivate the freedom to delete many edges. The trial objective grew out of the analysis of replacements in [the earlier approximation paper, Section 4](https://github.com/LamKappa/research-results/blob/77fa7772679fcedd2fc99e06db03e2ba60dafd66/results/steiner-forests/approximation/paper.pdf). Pricing individual connections left open how one simultaneous exchange could use a shared witness. Sections 4 and 5 of the [present paper](../paper.pdf) count the entire purchased union and the components that remain.

The proof changed during formalization. The construction uses independent [permutations](../formal/RP/Exchange/Incidence.lean) and [assigns the two end layers of each column](../formal/RP/Exchange/Shape.lean#L23) to put exactly one end terminal in each star. A [single column](../formal/RP/Exchange/Coarsen.lean) suffices for every strengthening of the requests. [Endpoint pairs](../formal/RP/Exchange/SplitGraph.lean) remove ambiguity about minimality in the split graph. The [verification record](../verification.md) covers the resulting construction. The example makes no prediction about which state a specific algorithm will visit.
