# All-target integer 3SUM on the Word RAM

**3sum/word-ram/v2 · AI research candidate.** This route uses bounded integer words on the Word RAM. No Real RAM packing is used. Solid arrows track retained techniques and proof dependencies. Dashed arrows mark changes of approach or feedback from checks.

```mermaid
flowchart TD
    subgraph S1["1 · Limit the corrections"]
        Liu["Yilin Liu<br/>Shift sites and correct"]
        He["Tao He<br/>Signed boxes and<br/>seven positions"]
        Masks["Fix mask frequencies<br/>Bound both moments"]
        Error["Extra front width<br/>in a trial cost"]
        Cost["Use reverse views<br/>at coincident sites"]
        Liu --> He
        He --> Masks
        Masks --> Cost
        Error -.->|repair| Cost
    end
    subgraph S2["2 · Bound the dense product"]
        Old["Word RAM v1<br/>Shared header"]
        Rank["Alman and coauthors<br/>Rectangular rank bound"]
        Format["Allow high keys to move<br/>Use the three dimensions"]
        Batch["Batch by rank prefix<br/>Read requested cells"]
        Fixed["Choose one power<br/>Clear denominators"]
        Old -.->|replace| Format
        Rank --> Format
        Format --> Fixed
        Fixed --> Batch
    end
    subgraph S3["3 · Recover positions"]
        Grid["Compute the colored grid<br/>and remove extra terms"]
        Prev["Word RAM v1<br/>Projection and<br/>residual moments"]
        Joint["Counts, signed sums<br/>and original witnesses"]
        Grid --> Joint
        Prev --> Joint
    end
    subgraph S4["4 · Check the same run"]
        Premise["Conditional reduction<br/>Rank still assumed"]
        Acute["Prove the rational<br/>rank case in Lean"]
        Single["Correct overlaps<br/>Separate three positions"]
        Result["Word RAM bounds checked<br/>Three lists and one list"]
        Premise -.->|discharge| Acute
        Acute --> Result
        Single --> Result
    end
    Cost --> Grid
    Batch --> Grid
    Joint --> Premise
    Joint --> Single
    classDef reuse fill:#dbeafe,stroke:#2563eb,color:#1e3a8a
    classDef candidate fill:#f3e8ff,stroke:#9333ea,color:#581c87
    classDef broken fill:#fee2e2,stroke:#dc2626,color:#991b1b
    classDef turn fill:#fff1cd,stroke:#bf8b24,color:#634300
    classDef verified fill:#dcfce7,stroke:#16a34a,color:#14532d
    class Liu,He,Old,Rank,Prev reuse
    class Masks,Joint,Premise candidate
    class Error broken
    class Cost,Format turn
    class Result verified
```

## Evidence

- [Liu, Section 6](https://hexagonmath.org/pdf/2612.02029v1#page=9) and [He’s account](https://github.com/HtBest/3sum-bound/blob/1fb7e2da07506d887db997e453af2853ae2c047e/README.md#L23-L84) trace displacement, masks and signed grouping. The [box coefficients](https://github.com/josephbebel/3sum-egret-transfer/blob/dbba2b556222d784632faf652b020c89a65c78e5/Submission/Shell/Boxes.lean#L12-L29) are also in Tao He’s code in Bebel’s repository. We retained the masks and changed their [multiplicities](../formal/BOne/Seven.lean#L20-L25). We already used reverse views when a trial calculation charged the front width twice. The repair corrected the cost estimate. The [paper](../paper.pdf), Sections 5 and 7, gives the corrected count and its cost.
- In v1 the [left and output legs shared a header](https://github.com/LamKappa/research-results/blob/5de31f8b0dc3a2e689ed0e41ffabee319def5695/results/3sum/word-ram/paper.tex#L781-L786). We removed that restriction by applying the [rectangular bound](https://hexagonmath.org/pdf/2612.05793v1#page=4). Rank-prefix batching was already in an earlier draft of this second article. The [finite rank table](../formal/BOne/Format.lean#L65-L74) and [batched implementation](../formal/BOne/BatchPaid.lean) separate the rank estimate from its memory cost.
- The grid feeds the [v1 projection and recovery method](https://github.com/LamKappa/research-results/blob/5de31f8b0dc3a2e689ed0e41ffabee319def5695/results/3sum/word-ram/paper.tex#L428-L755). The single-list proof uses [Liu’s two-bit separation](https://hexagonmath.org/pdf/2612.02029v1#page=6) for witnesses and a [separate correction](../formal/BOne/Distinct.lean#L108) for totals.
- The [conditional reduction](../formal/BOne/RankToRAM.lean#L47-L57) and the [proof supplying its rank input](../formal/BOne/Closed.lean#L25-L34) lead to the [charged statements](../formal/BOne/WordRAM.lean#L20-L24). See the [verification record](../verification.md) for the separate grid and source-order checks.

The diagram is a team retrospective. The earlier trial error and the order of changes are reported from project records. The linked materials support checking the final constructions and proof dependencies.
