# Steiner Forest with prescribed pairs

Solid arrows show development steps or technical dependencies. Dashed arrows mark a change of approach or feedback from a check.

```mermaid
flowchart TD
    subgraph S1["1 · Choosing which pairs share a tree"]
        A["When should a group<br/>be split?"]
        B["Recurse on both sides<br/>and reprice after buying"]
        C["Try dropping a<br/>purchase branch"]
        D["An outside link changes<br/>which route costs less"]
        F["Test all options against<br/>the same optimum"]
        E["Withdraw the proposed<br/>simplification"]
        A --> B
        A --> C
        B --> F
        C -.-> D
        D -.-> E
        F -.-> E
    end
    subgraph S2["2 · Comparing stopping and buying"]
        G["Record cuts and tight edges<br/>from moat growth"]
        H["Track how long each<br/>representative is active"]
        Ix["Use lifetimes to<br/>admit trial links"]
        I["Price exchanges in<br/>a trial forest"]
        R["Replay tight edges<br/>for the original pairs"]
        J["Label cuts by the<br/>pairs they separate"]
        Bx["Test deletions on<br/>purchased coordinates"]
        K["Fix short lists before<br/>choosing a subset"]
        M["One refund vector for<br/>all subsets of orders"]
        L["Price shared paths<br/>without double counting"]
        U["Use both sales and<br/>failed price tests"]
        N["Cancel the group charge<br/>on one comparison forest"]
        G --> H
        H --> Ix
        Ix --> I
        I --> R
        G --> J
        J --> Bx
        Bx --> K
        K --> M
        K --> L
        M --> U
        L --> U
        R --> N
        U --> N
    end
    subgraph S3["3 · Two algorithms"]
        P["Use the orders computed<br/>at each prefix"]
        Q["Round the orders into<br/>weighted batches"]
        V["Sample one order<br/>or stop at each step"]
        X["Certify deterministic cost<br/>against the generated LP"]
        Y["Serve all pairs per seed<br/>and bound the mean cost"]
        Z["Prove arithmetic and<br/>bit-time bounds for both"]
        P --> Q
        P --> V
        Q --> X
        V --> Y
        X --> Z
        Y --> Z
    end
    subgraph S4["4 · Proof verification"]
        W["Memory pressure<br/>halts a proof replay"]
        O["Refactor one<br/>induction proof"]
        T["Rebuild and recheck<br/>the proof export"]
        W -.-> O
        O --> T
    end
    E -.->|joint cost analysis| S2
    N --> S3
    Z -.-> S4
    classDef reuse fill:#dbeafe,stroke:#2563eb,color:#1e3a8a
    classDef candidate fill:#f3e8ff,stroke:#9333ea,color:#581c87
    classDef broken fill:#fee2e2,stroke:#dc2626,color:#991b1b
    classDef turn fill:#fff1cd,stroke:#bf8b24,color:#634300
    classDef verified fill:#dcfce7,stroke:#16a34a,color:#14532d
    class G,J,Bx reuse
    class B,C,H,I,R,K,L,M,Q,V candidate
    class D,W broken
    class E,N,O turn
    class T verified
```

## Evidence and limits

The team’s records trace two early questions. How should an algorithm split demands and reprice the remaining connections? How can its options compensate for one another on the same instance? Both questions preceded a test of a proposed simplification. Adding a shared path made the cheaper local route depend on an outside connection. The team withdrew the argument for dropping a recursive option. Later, work on pruning and replay for the original pairs helped bring grouping and connection costs into one analysis.

* The [stopping argument](../formal/RP/SF85/TrialReplay.lean#L70) replays tight edges after an exchange. On the purchase side, [deletion](../formal/RP/SF85/Parity.lean#L122) requires actual connections for the named pairs. [Short lists](../formal/RP/Ticket/Matrix.lean#L72) are fixed before any subset is chosen. The [shared edge charges](../formal/RP/SF85/SharedWindow.lean#L38) and [common refunds](../formal/RP/SF85/BadgeRefund.lean#L50) support the purchase estimate. Both estimates use the same comparison forest in [Proposition 1](../paper.pdf#page=4). The algorithm computes the orders without knowing that forest.
* Work on stronger relaxations informed the [LP constraints](../formal/RP/SF85/OfferRows.lean#L62) across possible purchases. The deterministic proof controls a [weighted sum over batches](../formal/RP/SF85/UniformBound.lean#L44). The [sampler](../formal/RP/SF85/Execution.lean#L180) uses individual orders. On feasible inputs every seed serves every pair, and the expected cost is compared with integer optimum.
* The [running-time proof](../formal/RP/Tempo/SyncFinal.lean#L71) covers both programs. A replay of an earlier proof was stopped for memory use. Refactoring the [induction step](../formal/RP/Tempo/SyncClip.lean#L64) preserved the existing statement types. The [verification record](../verification.md) identifies the successful checks.

The [first public paper](https://github.com/LamKappa/research-results/blob/73df9e93172ad698b7d79846b84486612c710e26/results/steiner-forests/approximation/paper.pdf) and [v2](../paper.pdf) have the same mathematical content. See the [contribution statement](../AI.md) for credit and review scope.
