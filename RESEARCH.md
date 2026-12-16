# AI research paths

[Integer Min-Plus Convolution with Unbounded Integer Registers](#integer-min-plus-convolution-with-unbounded-integer-registers) · [A 1.385-Approximation for Steiner Tree](#a-1385-approximation-for-steiner-tree)

Solid arrows trace the work and its technical dependencies. Dotted arrows mark context, changes of approach or feedback. An arrow into a frame leads to its single starting point. Parallel branches imply no order in time.

Blue marks inherited work, purple a candidate, red an obstacle, amber a change of approach and green a verified result. Each record gives the scope of verification.

## Integer Min-Plus Convolution with Unbounded Integer Registers

[Research record and sources](results/min-plus-convolution/integer-registers/research/route.md) · [Paper](results/min-plus-convolution/integer-registers/paper.pdf) · [Verification](results/min-plus-convolution/integer-registers/verification.md)

```mermaid
flowchart TD
    subgraph S1["1 · Min-plus convolution on unbounded integer registers"]
        Q["Each minimum, one witness<br/>and the exact tie count"]
        R["Full-precision<br/>recount"]
        C["Left array padded to<br/>b blocks of size b"]
        Q -.->|losers could tie| R
        Q -.->|block count gap| C
    end

    subgraph S2["2 · Two products for the same requests"]
        H["Shared request bands"]
        B["Theorem B<br/>Lifted transforms"]
        A["Theorem A<br/>Packing with row codes"]
        H --> B
        H --> A
    end

    subgraph S3["3 · Formalizing both bounds"]
        U["The v1 paper used<br/>several primes for B"]
        L["v1 Lean verified a<br/>finite cost bound for A"]
        N["B uses one prime<br/>per band"]
        M["Lean drafts for both<br/>time bounds"]
        U -.->|row frequency bound| N
        N --> M
        L -->|asymptotics on paper| M
    end

    subgraph S4["4 · Repairing the cost proofs"]
        F["Draft review flagged<br/>gaps in the cost proofs"]
        Y["B stores layers<br/>for reuse"]
        X["Both charge for raw<br/>input addresses"]
        F -.->|recomputation risk| Y
        F -.->|leading zeros| X
    end

    V["v3 Lean proved both<br/>time bounds, including<br/>bit costs for control"]
    P["Real 3SUM v1<br/>Lemma P"]
    Y --> V
    X --> V
    R --> S2
    C --> S2
    B --> U
    A --> L
    M --> S4
    P -->|one bucket| A

    classDef reuse fill:#dbeafe,stroke:#2563eb,color:#1e3a8a
    classDef turn fill:#fff1cd,stroke:#bf8b24,color:#634300
    classDef verified fill:#dcfce7,stroke:#16a34a,color:#14532d
    classDef broken fill:#fee2e2,stroke:#dc2626,color:#991b1b
    classDef candidate fill:#f3e8ff,stroke:#9333ea,color:#581c87
    class F broken
    class M candidate
    class P reuse
    class N turn
    class V verified
```

## A 1.385-Approximation for Steiner Tree

[Research record and sources](results/steiner-tree/approximation/research/route.md) · [Paper](results/steiner-tree/approximation/paper.pdf) · [Verification](results/steiner-tree/approximation/verification.md)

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
