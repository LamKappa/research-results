# Which connections can a purchase replace?

Solid arrows mark steps we retained or combined. Dashed arrows mark influences, obstacles or changes of approach. The two branches share one comparison forest. Their placement does not specify a discovery order.

```mermaid
flowchart TD
    subgraph S1["1 · Earlier work"]
        A["Which demands should<br/>share a tree?"]
        B["Growth history and<br/>one refund vector"]
        A --> B
    end
    subgraph S2["2 · Two comparisons"]
        V["Use one<br/>growth history"]
        C["Revisit clocks for<br/>one terminal set"]
        D["Retain old groups<br/>in trials"]
        E["Cut early, then<br/>reprice groups"]
        F["Can both credits<br/>hold together?"]
        G["Rank falls short<br/>in one block"]
        H["Limit the second<br/>credit by port"]
        V -.-> C
        C -.->|influence| D
        D --> E
        V -.-> F
        F -.-> G
        G -.-> H
        E --> P
        H --> P
        P["Use the same<br/>forest for both"]
    end
    subgraph S3["3 · Combining the estimates"]
        Q["Refine charges on<br/>the shared history"]
        J["Identify protected<br/>time intervals"]
        I["Track two ends of<br/>one demand per tree"]
        K["Use closures for<br/>the response LP"]
        L["Compare stopping and<br/>recursive purchases"]
        Q --> J
        Q --> I
        Q --> K
        J --> L
        I --> L
        K --> L
    end
    subgraph S4["4 · Formal verification"]
        N["Check payment eligibility<br/>and the bit program"]
        O["Rebuild from source<br/>and trace the axioms"]
        N --> O
    end
    S1 --> S2
    S2 --> S3
    S3 --> S4
    classDef reuse fill:#dbeafe,stroke:#2563eb,color:#1e3a8a
    classDef candidate fill:#f3e8ff,stroke:#9333ea,color:#581c87
    classDef broken fill:#fee2e2,stroke:#dc2626,color:#991b1b
    classDef turn fill:#fff1cd,stroke:#bf8b24,color:#634300
    classDef verified fill:#dcfce7,stroke:#16a34a,color:#14532d
    class B,C reuse
    class F candidate
    class G broken
    class H,K turn
    class O verified
```

## Evidence

In the [earlier forest algorithm](https://github.com/LamKappa/research-results/tree/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation), one refund vector already served many alternative orders. The random clocks in Appendix A of the analysis for [one terminal set](https://arxiv.org/abs/2612.27841v1) prompted the study of arrivals in the stopping trials. In a forest, touching a group can change the price paid for another group. The [stopping proof](../formal/RP/SF165/Stop/Summary.lean) separates early cuts from later discounts.

A proposed estimate raised the credit on certain three-cut edges to one half while keeping a quarter on all other nonbridges in the block. A counterexample during development showed that the joint request could exceed the available rank. We restricted which other edges could claim the quarter in that estimate. The [port restrictions](../formal/RP/SF165/Rate/Graph/Kinds.lean#L24) and [rank calculation](../formal/RP/SF165/Rate/Graph/JointRank.lean) implement the revised comparison. The solver sees cut labels. The proof follows [two endpoints](../formal/RP/SF165/Ledger/Wires.lean) that may cease to represent their groups.

The [joint comparison](../formal/RP/SF165/App/Combine.lean) takes both estimates on the same history. We replaced the proposed LP for choosing a common response with [averages of maximum closures](../formal/RP/SF165/Joint/Window.lean#L15) and charged the error. That LP was a subroutine. The [cost-dependent relaxation of the earlier paper](https://github.com/LamKappa/research-results/blob/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation/model.md) is a separate result. Checking eligibility for payments led to a revision of the comparison for two trees sharing a cut. The [last payment step](../formal/RP/SF165/App/Theorem.lean) discharges the assumption used in the earlier conditional argument.

The starting question, rejected estimate and changes of approach are a retrospective account based on the team's records. Source links show the retained mathematics. See [verification](../verification.md) for the independent rebuild and [contributions](../AI.md) for the division of work.
