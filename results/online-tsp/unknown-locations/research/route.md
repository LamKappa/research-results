# Closed online TSP with unknown locations

Solid arrows show how mathematical arguments or implementations were used. Dashed arrows mark feedback from review. The priority and checkpoint branches address different restrictions. Their positions in the diagram do not indicate a discovery order.

```mermaid
flowchart TD
    subgraph Start["General calendars"]
        A["SmartStart and the<br/>supplied suffix argument"]
        B["Project tools for<br/>metrics and bit costs"]
        C["Select a tour and<br/>update its alarm"]
        E["Verify the full frame<br/>and the static call"]
        F["The general controller<br/>Forward transfer and 5/2"]
        A --> C
        B --> F
        C --> F
        E -.->|review| F
    end
    subgraph Reverse["Service priority"]
        G["Supplied fixed-clock<br/>converse"]
        H["Shared depot, leaves<br/>and a fixed grid"]
        I["Compare departure<br/>across two histories?"]
        J["Charge to first service<br/>Replay the labels"]
        K["Reverse transfer and<br/>equality of infima"]
        G --> H
        H --> J
        I -.->|review| J
        J --> K
    end
    subgraph Check["Two release times"]
        L["Earlier tour search<br/>limited long steps"]
        M["Wait at a vertex<br/>on the same tour"]
        N["A tour ratio alone<br/>fails on a line"]
        O["Retain the tree bound<br/>Allow a new order"]
        P["Replace the tail<br/>29/12 for two dates"]
        L --> M
        M --> O
        N -.->|test| O
        O --> P
    end
    F -->|upper bound| K
    A -->|suffix bound| L
    B --> O
    classDef reuse fill:#dbeafe,stroke:#2563eb,color:#1e3a8a
    classDef candidate fill:#f3e8ff,stroke:#9333ea,color:#581c87
    classDef broken fill:#fee2e2,stroke:#dc2626,color:#991b1b
    classDef turn fill:#fff1cd,stroke:#bf8b24,color:#634300
    classDef verified fill:#dcfce7,stroke:#16a34a,color:#14532d
    class A,B,G reuse
    class C,H,L candidate
    class E,I,N broken
    class J,M,O turn
    class F,K,P verified
```

## Evidence

The starting derivation supplied the comparison with an offline suffix, two tour candidates, a forward transfer and an argument for a fixed departure clock. The [paper](../paper.pdf) describes the earlier waiting framework in Section 11. The general controller's review led to separate proofs for passing the whole frame and simulating a standalone static program.

The shared-depot construction already used a fixed grid before the switch from departure time to first service in the analysis. A service-order reader suffices for the static extraction. The proof then separates the feasible online controllers from the necessary observations used for the lower bound.

The checkpoint construction kept the first tour and replaced a detour search by a wait at a vertex. A line example tested why the existing estimate for its tree cost must be retained. Review also led to an installation rule that keeps exactly the started commands. The [claim map](../verification.md) gives the scope of the three arguments. See the [AI disclosure](../AI.md) for the division of work.
