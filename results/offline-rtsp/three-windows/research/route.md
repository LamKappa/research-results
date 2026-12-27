# How the three-window argument developed

We wanted one deterministic guarantee for arbitrary release calendars with service durations. Solid arrows show steps or technical dependencies. Dashed arrows show a change prompted by an obstacle, a related idea or a review.

```mermaid
flowchart TD
    subgraph S1["1 · Keeping an actual connection"]
        A["Coloured trails and<br/>suffix costs"]
        B["Remove part of<br/>an Euler tour"]
        C["Shared vertices can<br/>erase the saving"]
        D["Keep real visits as roots<br/>and match once"]
        A --> B
        B --> C
        C -.-> D
        A --> D
    end
    subgraph S2["2 · Replacing separate reward choices"]
        E["Grow the same forest<br/>from late to early"]
        F["A repeat earns<br/>no new prize"]
        G["Price the union of<br/>two pruned trees"]
        H["Use actual length<br/>left to travel"]
        I["Take one arc of the<br/>added travel"]
        J["Update rewards<br/>between walks"]
        K["Charge cuts and the<br/>remaining odd degrees"]
        E --> J
        G --> I
        H -.-> I
        I --> J
        F -.-> J
        J --> K
    end
    subgraph S3["3 · Checking the closed schedule"]
        L["One table row carries<br/>every time suffix"]
        M["Reuse static and<br/>bit algorithms"]
        N["Check release boundaries<br/>and waiting separately"]
        P["Two algorithms verified<br/>against the true optimum"]
        L --> P
        M --> P
        N -.-> P
    end
    D --> E
    K --> L
    classDef reuse fill:#dbeafe,stroke:#2563eb,color:#1e3a8a
    classDef candidate fill:#f3e8ff,stroke:#9333ea,color:#581c87
    classDef broken fill:#fee2e2,stroke:#dc2626,color:#991b1b
    classDef turn fill:#fff1cd,stroke:#bf8b24,color:#634300
    classDef verified fill:#dcfce7,stroke:#16a34a,color:#14532d
    class A,H,M reuse
    class B,E candidate
    class C,F broken
    class D,G,I,J,N turn
    class P verified
```

## What changed

1. Earlier group calculations reserved all vertices shared by several pieces of an Euler tour. Reconnecting those vertices could cost the saving. We retained the colour boundaries and used early visits as actual attachment points. The matching determines which components can be served there. The [paper](../paper.pdf) gives the resulting construction in Sections 2–3 and 7. The boundary method is related to [Traub, Vygen and Zenklusen, Section 5](https://arxiv.org/abs/1907.10376v1).
2. A forest at one cutoff gave way to one that grows through the layers while keeping its old rows. [Post and Swamy, Theorem 3.1](https://arxiv.org/abs/1411.4573v1) provides packing background. Separate reward choices could repeat a visit. We replaced the earlier rounding with a quota on the total value of distinct visits, then updated the remaining rewards. The argument adapts the growth and pruning ideas of [Garg](https://doi.org/10.1145/1060590.1060650) and [Breen et al.](https://arxiv.org/abs/2306.01867v2). The parity calculation adapts the distance potential of [Li, Section 3](https://arxiv.org/abs/2609.24944v3) and adds a charge for a deleted edge still in the core.
3. The idea of measuring the work still to travel also arose in the known-location online work. The [fixed randomized edition](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.tex#L2047-L2062) describes actual residual length. We adapted that idea when taking a fraction of the extra edges in Appendix B. Appendix D also prices late descendants using the forest already chosen. The two models have different information. Neither competitive ratio enters the offline proof.
4. Formalization used a single family of shores and a balanced-flow recovery algorithm. Review separated the [first eligible colour](../formal/Candidate/Offline2087/FirstAllowed.lean) from the departure bin. It also exposed an overstatement about [waiting](../formal/Candidate/Offline2087/Waiting.lean#L67). Direct travel can increase waiting while reducing completion. The [shared foundations](../formal/README.md#reused-foundations) and the [verification record](../verification.md) identify the checked inputs and results for both schedules.

This is a retrospective account of the development recorded by the team. The fixed public editions identify inspectable counterparts of the ideas and code. They do not establish a discovery order for parallel work. The recorded changes of approach are distinct from the formal claims.
