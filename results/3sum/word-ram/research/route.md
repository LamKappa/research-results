# All-target integer 3SUM on the Word RAM

**AI research candidate · 3sum/word-ram/v1.** The program uses signed integers with a fixed logarithmic word bound. The Real RAM work motivated the question about prescribed entries. Its large real registers are outside this model. Solid arrows trace the techniques carried into the proof and its cost analysis. Dashed arrows indicate motivation or revisions. The graph describes research decisions. Execution order is given in the paper.

```mermaid
flowchart TD
    subgraph S1["1 · Recast the requested entries"]
        Real["Prescribed entries<br/>on the Real RAM"]
        Long["Separated powers<br/>outgrow a short word"]
        Direct["Liu's site layouts<br/>and corrections"]
        Merge["Merge by level<br/>Identify extra terms"]
        Hash["Hash rows and<br/>collision cleanup"]
        Rank["Count nonzero minors<br/>in projected cells"]
        Real -.-> Long
        Direct --> Merge
        Long -.->|redesign| Merge
        Hash --> Rank
    end
    subgraph S2["2 · Filters"]
        Eval["Count returns first<br/>Expand after screening"]
        Cells["Bound distinct residuals<br/>per retained cell"]
        Gap["A wrong carry can<br/>preserve the sum"]
        Blocks["Reuse padded buffers<br/>across tail frequencies"]
        Score["Test squared errors<br/>with unit weights"]
        Eval --> Blocks
        Cells --> Score
        Gap -.->|avoid repeats| Score
    end
    subgraph S3["3 · Prove the joint Word RAM bounds"]
        Schedule["Charge the shift scan<br/>and column writes"]
        Sums["Signed sums, counts<br/>and original indices"]
        Run["One program in Lean<br/>Time and peak space"]
        Schedule --> Run
        Sums --> Run
    end
    Merge --> Eval
    Rank --> Cells
    Blocks --> Schedule
    Score --> Sums
    classDef reuse fill:#dbeafe,stroke:#2563eb,color:#1e3a8a
    classDef candidate fill:#f3e8ff,stroke:#9333ea,color:#581c87
    classDef broken fill:#fee2e2,stroke:#dc2626,color:#991b1b
    classDef turn fill:#fff1cd,stroke:#bf8b24,color:#634300
    classDef verified fill:#dcfce7,stroke:#16a34a,color:#14532d
    class Real,Direct,Hash reuse
    class Merge,Rank,Cells candidate
    class Long,Gap broken
    class Eval,Score,Blocks,Schedule turn
    class Run verified
```

## Evidence

- **Starting points.** The [Real RAM paper, Section 3](https://github.com/LamKappa/research-results/blob/c445d219781e87a60e66db52ad76e2c4ea5d7dfd/results/3sum/real-ram/paper.pdf#page=3) supplied the prescribed-entry question. The integer work retained the row-selection and cleanup approach discussed by [Wang, Sections 4–5](https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/paper/weighted-caching-3sum.pdf). [Liu's sites and corrections](https://hexagonmath.org/2612.02029v1), [the variance argument](https://hexagonmath.org/2612.01673v1) and [Zhou's spectral geometry](https://arxiv.org/abs/2611.38525v3) inform the evaluator.
- **Changes.** We made [the group-length test](../formal/Word3/ProbeStages.lean) part of row selection. It limits expansion even on trials that fail the subsequent rank test. [Digit carries](../formal/Word3/Carry.lean) and [unit-weight recovery](../formal/Word3/Zero.lean) separate genuine matches from false passes, even with signed cancellation. These transitions are a team retrospective. The arrows do not date discoveries.
- **Verification.** A shift matrix exists at every size. Its entries also have to be computed within the time bound. The [explicit traversal](../formal/Word3/ShiftOrder.lean) and [matrix writer](../formal/Word3/ShiftBuild.lean) compute it before row selection. The [column program](../formal/Word3/MainProduce.lean), [carry sweep](../formal/Word3/MainTour.lean) and [zero-start composition](../formal/Word3/MainBoot.lean) lead to [the joint statement](../formal/Word3/Theorem.lean#L13). See [the paper](../paper.pdf) and [checks and limits](../verification.md).
