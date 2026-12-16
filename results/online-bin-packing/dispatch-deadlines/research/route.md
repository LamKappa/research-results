# Online Bin Packing with Dispatch Deadlines · AI research path

We studied deterministic rules with immediate, irrevocable placement. Solid arrows show technical steps or how results came together. Dotted arrows mark motivation, obstacles, changes of scope or review feedback. Parallel branches imply no discovery order.

```mermaid
flowchart TD
    subgraph S1["1 · Closing the deterministic gap"]
        Split["Chiang et al.<br/>Deadline bisection"]
        Stop["Voluntary openings<br/>can end a phase"]
        Draft["Stock of tiny items<br/>Two potentials"]
        Gain["Uniform gain in<br/>all four cases"]
        FF["Chiang et al.<br/>FF upper bound"]
        Match["Deterministic<br/>optimum 16/7"]
        Split --> Draft
        Stop -.-> Draft
        Draft --> Gain
        Gain -->|lower| Match
        FF --> Match
    end
    subgraph S2["2 · Comparing placement rules"]
        Why["We varied the<br/>choice of bin"]
        EF["Earliest-Fit<br/>Bin due soonest"]
        Example["Five items<br/>EF 3 bins, FF 2"]
        Group["Projection to<br/>ordinary packing"]
        Min["Minima test<br/>Fixed comparisons"]
        BF["BF upper bound<br/>Disjoint intervals"]
        Space["Small items<br/>and spare space"]
        Classes["FF up to 1/3 or<br/>three classes"]
        First["v1 · Six theorems<br/>on bin records"]
        Why --> EF
        EF -.-> Example
        Why --> Group
        Group --> Min
        Group --> BF
        Why --> Space
        Space --> Classes
        Example -->|repeat + points| First
        Min --> First
        BF --> First
        Classes --> First
    end
    subgraph S3["3 · Capping every item"]
        Cap["A cap on all sizes"]
        Large["Above 1/3<br/>Finer grid"]
        Small["At most 1/3<br/>Mid-block stops"]
        Loads["At most 1/3<br/>Two FF load bounds"]
        Curve["v2 · FF optimal<br/>at every cap"]
        Cap --> Large
        Cap --> Small
        Cap --> Loads
        Large --> Curve
        Small -->|lower| Curve
        Loads -->|upper| Curve
    end
    subgraph S4["4 · Auditing the Lean statements"]
        Check["Paper and Lean<br/>side by side"]
        Gap["Early dispatch link<br/>only in prose"]
        Pairs["Pair load bound<br/>as a premise"]
        Trips["Dated trips and<br/>matching records"]
        Derive["Pair bound from<br/>Any-Fit"]
        Final["v4 · Lean replay<br/>Theorems 1–7<br/>and Lemma 1"]
        Check -.-> Gap
        Check -.-> Pairs
        Gap -.-> Trips
        Pairs -.-> Derive
        Trips --> Final
        Derive --> Final
    end
    S1 -.->|motivation| S2
    S2 -.->|new question| S3
    S1 -->|stock for lower bounds| S3
    S3 -.->|check coverage| S4
    classDef reuse fill:#dbeafe,stroke:#2563eb,color:#1e3a8a
    classDef candidate fill:#f3e8ff,stroke:#9333ea,color:#581c87
    classDef broken fill:#fee2e2,stroke:#dc2626,color:#991b1b
    classDef turn fill:#fff1cd,stroke:#bf8b24,color:#634300
    classDef verified fill:#dcfce7,stroke:#16a34a,color:#14532d
    class Split,FF reuse
    class Draft,EF candidate
    class Stop,Example,Gap,Pairs broken
    class Gain,Space,Cap,Trips,Derive turn
    class Match,First,Curve,Final verified
```

## Evidence

**Team account.** The ISAAC 2026 Best Paper talk inspired this work. A contributor recalls that Chiang, Hon, Iwama and Yang announced the tight Best-Fit (BF) value there. The [program](https://www.algo-door.com/isaac2026/program.html) documents the occasion only. We derived our proof knowing the value and claim neither priority nor a distinct proof. The early ChatGPT drafts already had the stock, four stopping cases and two potentials for the general lower bound, plus weights and recursive groups for BF.

**What the public versions show**

- **v1.** [Chiang et al.](https://doi.org/10.4230/LIPIcs.ISAAC.2026.24) gave the First-Fit (FF) upper bound (Theorem 4) and deadline bisection (Section 5). Our [general lower bound](https://github.com/LamKappa/research-results/blob/81bd0bca0b816b0454ef6ddd2cf2f2448f24940d/results/online-bin-packing/dispatch-deadlines/paper.tex#L359-L566) prices the remaining stock and proves progress even when a rule opens a bin voluntarily.
- The [minima test](https://github.com/LamKappa/research-results/blob/81bd0bca0b816b0454ef6ddd2cf2f2448f24940d/results/online-bin-packing/dispatch-deadlines/paper.tex#L230-L296) requires an Any-Fit rule realizing a fixed pairwise comparison. [Earliest-Fit](https://github.com/LamKappa/research-results/blob/81bd0bca0b816b0454ef6ddd2cf2f2448f24940d/results/online-bin-packing/dispatch-deadlines/paper.tex#L775-L847) (EF) compares deadlines before insertion. Its lower bound adds point arrivals after repeated batches. Its upper bound uses offline dispatch times. In the [BF argument](https://github.com/LamKappa/research-results/blob/81bd0bca0b816b0454ef6ddd2cf2f2448f24940d/results/online-bin-packing/dispatch-deadlines/paper.tex#L897-L920), replacing one minimum in the weight calculation proves that deficit intervals are disjoint.
- **v2.** The [size cap](https://github.com/LamKappa/research-results/blob/bcf6385141c7afa51e8065bf33ad90176429f799/results/online-bin-packing/dispatch-deadlines/paper.tex#L924-L997) limits every item. The [v1 cutoff](https://github.com/LamKappa/research-results/blob/81bd0bca0b816b0454ef6ddd2cf2f2448f24940d/results/online-bin-packing/dispatch-deadlines/paper.tex#L616-L635) governs only when FF is required. The [block construction](https://github.com/LamKappa/research-results/blob/bcf6385141c7afa51e8065bf33ad90176429f799/results/online-bin-packing/dispatch-deadlines/paper.tex#L1207-L1285) adapts the stock and two potentials from stage 1. The FF upper bound uses Chiang et al.’s proof of Claim 11.
- **v4.** After the v3 display edit, we linked [early dispatch](https://github.com/LamKappa/research-results/blob/cf313dfd1ecba9ffa71e1fcb026849f81e815fa1/results/online-bin-packing/dispatch-deadlines/verification.md#dispatch-and-causality) to permanent records, preserving assignments and costs. Arrivals take precedence at equal times. We also derived [the pair load bound](https://github.com/LamKappa/research-results/blob/cf313dfd1ecba9ffa71e1fcb026849f81e815fa1/results/online-bin-packing/dispatch-deadlines/formal/Candidate/Dispatch/Exposure.lean#L9-L31) from Any-Fit. The [Lean statements](https://github.com/LamKappa/research-results/blob/cf313dfd1ecba9ffa71e1fcb026849f81e815fa1/results/online-bin-packing/dispatch-deadlines/formal/Candidate/Dispatch.lean#L13-L101) and [replays](https://github.com/LamKappa/research-results/blob/cf313dfd1ecba9ffa71e1fcb026849f81e815fa1/results/online-bin-packing/dispatch-deadlines/verification.md#checks-on-the-v4-inputs) are from v4. Version 5 adds this account only.
