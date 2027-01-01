# How the first trip came to determine the next one

For closed Online RTSP with known locations, the key change was to make a second scan depend on a first trip the vehicle could actually have taken. Solid arrows trace how a requirement or a method led to the next step. Dashed arrows mark checks and the revisions they prompted. The diagram follows the development of the proof. On an actual trip the vehicle buys any root copies during the first pass, before measuring the bill. This is a retrospective account of the methods.

```mermaid
flowchart TD
    subgraph S1["1 · What the earlier method provided"]
        A["Group visits on one<br/>directed circle"]
        B["Reserve a connection<br/>before opening pieces"]
        C["Choose a return after<br/>the same early trip"]
        D["Keep one history<br/>per possible row"]
        A --> C
        B --> D
    end
    subgraph S2["2 · A restart on each history"]
        E["A mean bill can<br/>underprice the restart"]
        F["Type 19 pays to retain<br/>old pieces as roots"]
        G["Bound large row costs<br/>with pair tests"]
        H["Size the next scan<br/>on the selected row"]
        J["A batch total can<br/>hide a late return"]
        K["Recut the fixed list<br/>at the same cutoff"]
        E -.-> H
        H --> F
        F --> G
        H -.-> J
        J -.-> K
    end
    subgraph S3["3 · Combining and checking the costs"]
        L["Charge travel and delay<br/>on one time axis"]
        M["Recompute every<br/>countdown column"]
        N["Check both budgets<br/>on all 54 intervals"]
        L --> N
        L --> M
        M --> N
    end
    D -.-> S2
    C --> S3
    G --> S3
    K --> S3
    classDef reuse fill:#dbeafe,stroke:#2563eb,color:#1e3a8a
    classDef candidate fill:#f3e8ff,stroke:#9333ea,color:#581c87
    classDef broken fill:#fee2e2,stroke:#dc2626,color:#991b1b
    classDef turn fill:#fff1cd,stroke:#bf8b24,color:#634300
    classDef verified fill:#dcfce7,stroke:#16a34a,color:#14532d
    class A,B,C,D reuse
    class E,J broken
    class F,H candidate
    class G,K,L turn
    class M,N verified
```

## What the arrows mean

**One trip, several comparisons.** We kept the common early journey and the actual choice among returns. The two-way allocation in [Section 4](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.pdf#page=8) lets groups share its saving. Keeping a residual tree before a piece opens makes a conditional charge possible. The [history table in Section 11](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.pdf#page=28) develops an earlier approach to representing choices by extendible prefixes. The [transition](https://arxiv.org/html/2611.08869v1#S4) and [snapshot](https://arxiv.org/html/2611.08869v1#S6.SS3) arguments of Abdi et al. were a methodological influence. Only private indices are random here. We use no random input order or external samples.

**What had to change.** A first-pass mean cannot determine the cost of a nonlinear continuation. [Section 1.1](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.pdf#page=2) gives a two-outcome example. Paying for a copy of an old piece lets the proof control the effect of heavily used identifiers. Pair tests and a sum of squares then bound a positive deviation before averaging. The second pass uses a separate index on the actual remaining tour. Type 13 adapts the two levels of root eligibility also described in the [deterministic companion, Section 5](https://github.com/LamKappa/research-results/blob/ce029784e2efebfb5118b05ed28d7cecb7ed66de/results/online-rtsp/known-locations/paper.pdf). The roots comparison circulated in working form within the project before either public edition. No deterministic competitive bound is used as an input.

**What was repaired and checked.** [Section 9](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.pdf#page=21) shows why a single positive part for an interrupted batch can lose a unit of delay. We fixed eligibility once and split the resulting service list into equal lengths, paying for every reconnection. The [second grid calculation](../certificates/grid_check.cpp) extends the earlier sampled check to all nonzero bins. It shares a price generator with the first calculation. A [separate calculation](../certificates/curve_check.cpp) tests those local bounds. The [verification record](../verification.md) distinguishes the mathematical argument from the computations and gives the remaining trust assumptions. Lean formalization is incomplete.
