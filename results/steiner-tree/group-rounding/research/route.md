# Steiner Tree through group rounding

Solid arrows show work retained in the next step. Dotted arrows mark a motivation or a check that changed the argument. The stages summarize dependencies. They do not date discoveries.

```mermaid
flowchart TD
    subgraph S1["1 · Repricing a group"]
        A["Li et al.<br/>Rooted groups and clocks"]
        B["Steiner Forest work<br/>Overlapping savings"]
        C["Several stops on<br/>one comparison tree"]
        A --> C
        B -.-> C
    end
    subgraph S2["2 · The chain obstruction"]
        D["Joint marks offset<br/>clock overlap"]
        E["A short rerouting<br/>could save nothing"]
        F["Prices that retain<br/>a distance gap"]
        G["Retain the middle mark<br/>on nearly tight chains"]
        D --> F
        E -.-> F
        E -.-> G
    end
    subgraph S3["3 · Long stems"]
        H["Local prices plus<br/>chain savings"]
        I["Review found three losses<br/>on one long stem"]
        J["Larger allowance<br/>Same price table"]
        H -.-> I
        I --> J
    end
    subgraph S4["4 · Verifying the algorithm"]
        K["Verified fork prices<br/>and ten-fork blocks"]
        L["Repaired rates and<br/>original paths"]
        M["Earlier graph and<br/>four-tape libraries"]
        N["Steiner Tree below 23/18<br/>Deterministic polynomial<br/>bit time"]
        K --> N
        M --> N
        L --> N
    end
    S1 --> D
    S1 --> E
    F --> S3
    G --> S3
    S3 --> K
    S3 -.->|formalization| L
    classDef reuse fill:#dbeafe,stroke:#2563eb,color:#1e3a8a
    classDef candidate fill:#f3e8ff,stroke:#9333ea,color:#581c87
    classDef broken fill:#fee2e2,stroke:#dc2626,color:#991b1b
    classDef turn fill:#fff1cd,stroke:#bf8b24,color:#634300
    classDef verified fill:#dcfce7,stroke:#16a34a,color:#14532d
    class A,B,M reuse
    class E,I broken
    class F,G,J turn
    class H candidate
    class N verified
```

## What changed

We began with [Li, Zeng, Zhang and Zhang, Sections 3–6 and Appendix A](https://arxiv.org/pdf/2612.27841v1). They already stop a descent on a path to a mark. We kept their rooted groups and purchase rule, and used their early and late analysis with a different cutoff. Work on Steiner Forest prompted us to check whether several savings could actually coexist. In Steiner Tree the previous purchases already connect marked members to the root. The group tree is a comparison support. The [late comparison](../formal/DD/Late/Real.lean) combines the choices for a fixed pattern of marks before taking expectations.

A first short rerouting could lose all its useful width when lengths changed. We retained the option of closing at an interior mark. Rates shared between leaves supplied a separate early gain. Passing the distance gap made the remaining near-equalities recognizable in the [local inequalities](../formal/DD/Tile/Value.lean). Review of a preliminary estimate caught simultaneous losses on one long stem. The [corrected sum](../formal/DD/Constants.lean#L66) fits the revised allowance without changing the table.

In formal verification we replaced overlapping chain windows by [disjoint blocks of ten](../formal/DD/Block/Ten.lean). We also used a [weak minimization with exact repair](../formal/DD/LLP/Solver.lean) and [explicit paths at each scale](../formal/DD/Scale/Restore.lean). The [machine and cost proofs](../formal/DD/Finish.lean#L37) refer to one output. A separate review of the outside-leaf quantifier led to the [supplement](../formal/Exterior.lean#L447).

The history of the preliminary estimates comes from project records. The [paper](../paper.pdf), [code provenance](../NOTICE.txt) and [verification record](../verification.md) document the released argument and its scope. No approximation bound for Steiner Forest is used.
