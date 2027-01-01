# A relaxation for the same Steiner forest

The question was whether the deterministic forest already had a stronger guarantee. Solid arrows show what was retained or proved from earlier steps. Dashed arrows identify a limitation or feedback from checking. The branches can be read in parallel.

```mermaid
flowchart TD
    subgraph S1["1 · Two earlier comparisons"]
        A["Earlier LP<br/>Shared refunds"]
        B["Integer proof<br/>Fixed trials and purchases"]
        C["Keep the forest algorithm<br/>and seek an LP bound"]
        A --> C
        B --> C
    end
    subgraph S2["2 · What the proof had to retain"]
        D["Compare with any<br/>minimal completion"]
        E["Bound the trial mean<br/>before choosing a replay"]
        F["Costs alone forget<br/>which edges remain"]
        G["Fix refunds, then keep<br/>a subset per purchase"]
        I["One comparison for<br/>both alternatives"]
        D --> E
        D -.-> F
        F -.-> G
        D --> G
        E --> I
        G --> I
    end
    subgraph S3["3 · The joint output"]
        J["Use the actual orders<br/>in recursive rows"]
        K["Contraction can hide<br/>a free bridge"]
        L["Test the original<br/>support too"]
        M["Count terms and<br/>print the matrix"]
        N["Lift feasible sets<br/>and bound cost at<br/>real feasible points"]
        O["Theorem 1.1<br/>20 independent checks"]
        J -.-> K
        K -.-> L
        J --> L
        L --> M
        L --> N
        M --> O
        N --> O
    end
    S1 --> S2
    S2 --> S3
    classDef reuse fill:#dbeafe,stroke:#2563eb,color:#1e3a8a
    classDef broken fill:#fee2e2,stroke:#dc2626,color:#991b1b
    classDef turn fill:#fff1cd,stroke:#bf8b24,color:#634300
    classDef verified fill:#dcfce7,stroke:#16a34a,color:#14532d
    class A,B reuse
    class F,K broken
    class D,E,G,L turn
    class O verified
```

## Evidence

- The [earlier LP](https://github.com/LamKappa/research-results/tree/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation) and [the integer proof](https://github.com/LamKappa/research-results/tree/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum) supplied different parts of the argument. The question and the order of development are retrospective. See [contributions](../AI.md). Neither obstacle invalidates an earlier guarantee.
- [Proposition 3.1](../paper.pdf#page=12) uses the [mean before replay](../formal/RP/SF165LP/MeanBound.lean#L45) and [a single assignment of refunds](../formal/RP/SF165LP/Certified.lean#L22) at one parent. The refunds are fixed before any of the residual subsets is chosen. Different purchases can leave different subsets. The proof for [arbitrary compatible budgets](../formal/RP/SF165LP/Pooling.lean) then applies to the written rows.
- The [free bridge check](../formal/Audit/BoundaryReview.lean#L77) explains the separate original support. The [projection and ratio](../formal/RP/SF165LP/Result.lean#L25-L57) and [printing guarantees](../formal/RP/SF165LP/Print.lean) concern this matrix. The [independent checks](../verification/contracts.md) used an incremental build on the [previously checked base](../verification.md).
