# Integer Min-Plus Convolution with Unbounded Integer Registers

In [Model A](../paper.tex#L172), ordinary control, addressing, input and output are charged by the bit. The [registers](../paper.tex#L183) start with the sole constant one. Each exact addition, subtraction or comparison costs one step.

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

Solid arrows trace progress and technical dependencies. Dotted arrows mark changes of approach or review feedback. Arrows ending at a frame lead to its single top node. Stage numbers group the work by topic. Version labels give the release order. Our team records document the early block count gap. The public paper shows only the corrected partition.

**Full output.** We needed a minimum, an original witness and the exact tie count at every attainable index sum of two signed integer arrays. Our early size estimate capped block length but left the number of blocks uncontrolled. We [fixed both for the padded left array](../paper.tex#L225). A [pair that lost at lower precision could still tie](../paper.tex#L263), so we kept one local witness for the search and [recounted at full precision](../paper.tex#L490). Both branches used the same [sparse count requests](../paper.tex#L297) and [grouped them into bands](../paper.tex#L397).

**The inherited product.** For Theorem A we specialized [Real 3SUM v1, Lemma P, Section 3, equation (1)](https://github.com/LamKappa/research-results/blob/c445d219781e87a60e66db52ad76e2c4ea5d7dfd/results/3sum/real-ram/paper.tex#L250) to one bucket, unit weights and scale one. Neither three-list search was used. We [retained 56 modules](../LICENSE.md) and [adapted the pointer program](../formal/IntegerAP.lean#L406) to deterministic integer computation. We built all wide integers from one, paying for each addition, subtraction and comparison. We also charged [ordinary control](../formal/Evidence/Prescribed.lean#L20) and [reading out the counts](../formal/IntegerAP.lean#L451).

**The second product.** The [row codes](../paper.tex#L407) enlarged the packed range in A. For Theorem B the [v1 appendix](https://github.com/LamKappa/research-results/blob/a74874c570bafd7225bb48c008e8c64653eee929/results/min-plus-convolution/integer-registers/paper.tex#L492) kept the request bands and replaced the codes with lifted transforms. It [combined several primes](https://github.com/LamKappa/research-results/blob/a74874c570bafd7225bb48c008e8c64653eee929/results/min-plus-convolution/integer-registers/paper.tex#L646) for general counts. For the v3 proof we used a tighter bound on the convolution requests. Each row fixes the left block and can occur [at most once per output index](../formal/Evidence/OnePrime.lean#L31). The prime needed to separate rows in an occupied band already [exceeds every local count](../formal/Evidence/OnePrime.lean#L86). The general multiple-prime procedure remains a paper argument.

**Scope of the Lean proofs.** The [v1 Lean result](https://github.com/LamKappa/research-results/blob/a74874c570bafd7225bb48c008e8c64653eee929/results/min-plus-convolution/integer-registers/paper.tex#L434) covered the output and a finite charge for A. The [simulation and asymptotic bound](https://github.com/LamKappa/research-results/blob/a74874c570bafd7225bb48c008e8c64653eee929/results/min-plus-convolution/integer-registers/paper.tex#L487) still relied on paper arguments. We extended formalization to both time bounds.

**Review and repair.** [AI review of the v3 draft](../verification.md#reproduction-and-trust) found that decoded widths could hide the cost of addressing long strings of leading zeros. We [charged raw input addresses](../formal/Evidence/ControlInput.lean#L285) in the [controller shared by both programs](../formal/Evidence/Control.lean#L14). The review also found that counting a transform layer once required sharing its results. For B we [stored each layer](../formal/Evidence/FastNet.lean#L39) for [later layers to reuse](../formal/Evidence/FastRun.lean#L66) and [charged complete vector calls](../formal/Evidence/ChargeProof.lean#L59). The v3 proofs of [A](../formal/Evidence/TheoremA.lean#L81) and [B](../formal/Evidence/TheoremB.lean#L16) cover Model A. They give no such bound for a short-word Word RAM or native Lean evaluation.

[CC BY 4.0](../LICENSE.md)
