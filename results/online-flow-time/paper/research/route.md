# How the joint bound emerged

Our starting question was how much an online scheduler gains when a job rules out most of an interval of processing times. Solid arrows show technical dependencies or steps that led to a result. Dashed arrows show questions or review feedback. The diagram groups related work and does not claim a discovery order between branches.

```mermaid
flowchart TD
    subgraph Up["1 · Gradual disclosure"]
        A["Successive gaps"]
        B["Queue, stack and<br/>effective classes"]
        C["Counting chunks costs<br/>an extra factor"]
        D["Group by labels of<br/>unfinished offline jobs"]
        E["Two cuts give<br/>a linear bound"]
        A --> C
        B --> D
        C -.-> D
        D --> E
    end
    subgraph Low["2 · Shared lists"]
        F["Finite geometric law"]
        G["Last gap can<br/>dominate the scale"]
        H["Charge excess only<br/>at the last entry"]
        J["Two sharp families"]
        F --> G
        G -.-> H
        H --> J
    end
    E --> T["Joint bound for<br/>job-specific lists"]
    J --> T
    J -.-> W["Job-specific pairs<br/>Deterministic<br/>lower bound of 3"]
    subgraph Checks["3 · Causality"]
        I["Tie choices could use<br/>the total job count"]
        N["Match visible IDs<br/>across job counts"]
        K["Lean proofs and<br/>independent replay"]
        I -.-> N
        N --> K
    end
    T -.-> Checks
    classDef reuse fill:#dbeafe,stroke:#2563eb,color:#1e3a8a
    classDef candidate fill:#f3e8ff,stroke:#9333ea,color:#581c87
    classDef broken fill:#fee2e2,stroke:#dc2626,color:#991b1b
    classDef turn fill:#fff1cd,stroke:#bf8b24,color:#634300
    classDef verified fill:#dcfce7,stroke:#16a34a,color:#14532d
    class B reuse
    class A,E,F,J,T,W candidate
    class C,G,I broken
    class D,H,N turn
    class K verified
```

## Where the changes matter

- [Balance](https://doi.org/10.1137/1.9781611978971.47) and [ESA 2026, §5.1](https://doi.org/10.4230/LIPIcs.ESA.2026.128) supply the queue and stack. The factor in the diagram comes from counting chunks in the ESA analysis, §5.4, equation (3). [Effective classes](https://arxiv.org/abs/2609.07402v1) track the current wait. We used a separate label starting at each original release. Combining the two cuts during review yielded the single volume term in [equation (9)](https://github.com/LamKappa/research-results/blob/2c9f4ebb4fc14caafcefdf2778d861cd5fbc4fa9/results/online-flow-time/paper/paper.pdf#page=8).
- In the [common-list argument](https://github.com/LamKappa/research-results/blob/2c9f4ebb4fc14caafcefdf2778d861cd5fbc4fa9/results/online-flow-time/paper/paper.pdf#page=9), a large final gap can make the direct prefix bound weak. The correction uses the probability of reaching that gap. [Two choices of the list](https://github.com/LamKappa/research-results/blob/2c9f4ebb4fc14caafcefdf2778d861cd5fbc4fa9/results/online-flow-time/paper/paper.pdf#page=3) give the joint lower bound. The certified estimate uses the same bounds after [merging the initial prefix](https://github.com/LamKappa/research-results/blob/2c9f4ebb4fc14caafcefdf2778d861cd5fbc4fa9/results/online-flow-time/paper/paper.pdf#page=11).
- The sharp common-list cases led us to examine the question about job-specific pairs. Their use as the two parameter examples on page 3 is an expository choice. A separate [deterministic construction](https://github.com/LamKappa/research-results/blob/2c9f4ebb4fc14caafcefdf2778d861cd5fbc4fa9/results/online-flow-time/paper/paper.pdf#page=13) relies on unannounced future releases. It is independent of the joint bound.
- In reviewing the formal model we found that requiring causality separately for each fixed job set allowed tie choices to depend on its cardinality. The revised [policy definition](../formal/OFT/Information.lean) compares arbitrary finite job sets. [Prefix consistency](../formal/OFT/UnknownCount.lean) rules out this behavior. This revision changed the formal interface and retained the competitive factors.

See [verification](../verification.md) for the evidence available in this version and [AI use](../AI.md) for contributions.
