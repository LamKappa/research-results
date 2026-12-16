# AI research paths

Solid arrows trace the work and its technical dependencies. Dotted arrows mark context, changes of approach or feedback. An arrow into a frame leads to its single starting point. Parallel branches imply no order in time.

Blue marks inherited work, purple a candidate, red an obstacle, amber a change of approach and green a verified result. Each record gives the scope of verification.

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
