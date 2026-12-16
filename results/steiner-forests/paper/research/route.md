# Two budgets for Steiner forests

We adapted [harmonic witness methods](https://github.com/LamKappa/research-results/blob/f945319d20729eb1b305760db42f7fb8f3b7b0bc/results/steiner-forests/paper/paper.tex#L219-L228) to two ways of limiting a network. Each witness edge represents a path. Solid arrows trace technical reuse and how we combined the notes. Dotted arrows mark changes of approach or review feedback. The branches imply no order of discovery.

```mermaid
flowchart TD
    subgraph Base["1 · Shared construction"]
        A["Cut trees into<br/>shallow pieces"]
        H["Harmonic charges<br/>for shared paths"]
        A --> H
    end
    subgraph Quota["2a · Component budget"]
        Q["Keep n − k acyclic<br/>witness edges"]
        R["Compute refunds from<br/>capped merge counts"]
        C["Sample thresholds<br/>for color tables"]
        D["Trim the dual chain<br/>once at stopping"]
        K["K1 · Forest and dual<br/>K2 · LP gap by a limit"]
        Q --> R
        R --> C
        R --> D
        C --> K
        D --> K
    end
    subgraph Sites["2b · Facility budget"]
        O["One red root edge<br/>per facility piece"]
        B["Some edges have no<br/>balanced one-edge swap"]
        E["F2 · Match red counts<br/>with up to p + 1 blocks"]
        F["F1 · Hard site limit<br/>and total price bound"]
        O --> B
        B -.-> E
        E --> F
    end
    M["Paper v1 · Two notes,<br/>two exchange rules"]
    subgraph Proof["3 · From output proofs to bit time"]
        T["K1 source accounting<br/>left tape time open"]
        W["Simulate both searches<br/>on four tapes"]
        V["v2 · Lean proofs of<br/>K1, K2, F1 and F2"]
        T -.-> W
        W --> V
    end
    Base --> Quota
    Base --> Sites
    K --> M
    F --> M
    M -.-> Proof
    classDef reuse fill:#dbeafe,stroke:#2563eb,color:#1e3a8a
    classDef candidate fill:#f3e8ff,stroke:#9333ea,color:#581c87
    classDef broken fill:#fee2e2,stroke:#dc2626,color:#991b1b
    classDef turn fill:#fff1cd,stroke:#bf8b24,color:#634300
    classDef verified fill:#dcfce7,stroke:#16a34a,color:#14532d
    class A,H reuse
    class Q,O candidate
    class B,T broken
    class E,W turn
    class V verified
```

## Evidence and scope

**Component count.** We replaced enumeration of terminal assignments with a color search at sampled price thresholds. The [component note](https://github.com/LamKappa/research-results/blob/d81f9b1c5907b02ae3832c5c0d539a9af8f33d51/results/steiner-forests/k-sum/proof.md) uses a chain of partitions to price replacements for $n$ terminals. The final chain supplies the dual certificate. An early table priced witness loads. The [published table](https://github.com/LamKappa/research-results/blob/f945319d20729eb1b305760db42f7fb8f3b7b0bc/results/steiner-forests/paper/paper.tex#L576-L610) minimizes raw tree price before the search tests anchor choices. In a draft, subtracting the stopping tolerance could give a negative upper bound for a zero refund tail. [Section 5.1](https://github.com/LamKappa/research-results/blob/f945319d20729eb1b305760db42f7fb8f3b7b0bc/results/steiner-forests/paper/paper.tex#L637-L654) handles the zero case separately.

**Facility count.** The [facility note](https://github.com/LamKappa/research-results/blob/dcefc381887b9737ac42cf1a87d886029a02fdc6/results/steiner-forests/k-median/proof.md) shares the shallow pieces and harmonic estimate. Its argument works without the component LP or color search. Each red edge names a site. To overcome the [single-edge obstruction](https://github.com/LamKappa/research-results/blob/f945319d20729eb1b305760db42f7fb8f3b7b0bc/results/steiner-forests/paper/paper.tex#L165-L188), F2 groups up to $p+1$ blocks of at most $p$ edges each. F1 compares each exchange against the same tree to bound the total cost of edges and openings.

**Running time.** An early K1 cost model in Lean left open how many tape steps the search needed. We retained the 17 modules of the [standalone project](https://github.com/LamKappa/research-results/blob/8a85d59cc5c37a9ad2bc7a1e7e98277c08f94094/results/steiner-forests/k-sum/verification.md), which covered K1 outputs and K2. The [combined proofs](https://github.com/LamKappa/research-results/blob/bcbbf0ba87a9de36fa03da0c368ec012781b7157/results/steiner-forests/paper/formal/README.md#how-execution-enters-the-proof) count steps through output. K1 uses one polynomial degree for every precision. F1 fixes precision first.

Draft changes are our retrospective account. The [paper’s source map](https://github.com/LamKappa/research-results/blob/f945319d20729eb1b305760db42f7fb8f3b7b0bc/results/steiner-forests/paper/paper.tex#L1103-L1129) and [v2 checks](https://github.com/LamKappa/research-results/blob/bcbbf0ba87a9de36fa03da0c368ec012781b7157/results/steiner-forests/paper/verification.md) document the published results. The [Lean variants](https://github.com/LamKappa/research-results/blob/bcbbf0ba87a9de36fa03da0c368ec012781b7157/results/steiner-forests/paper/formal/README.md#how-the-proofs-differ-from-the-manuscript) prove K2 directly and use integer potentials for F2.
