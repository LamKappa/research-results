# Steiner Forest with prescribed pairs

Solid arrows show technical dependencies or development steps. Dashed arrows record checks and changes of approach. Two complementary estimates refer to one unobserved comparison forest.

```mermaid
flowchart TD
    subgraph S1["1 · Growth and parity"]
        A["Price cuts until their<br/>demands are met"]
        B["Label hidden forest edges<br/>by their users"]
        C["Replace parts of a trial tree<br/>and replay tight edges"]
        D["Test what an order<br/>can replace"]
        A --> C
        A --> D
        B --> D
    end
    subgraph S2["2 · Orders"]
        E["Short lists for subsets<br/>of retained rows"]
        F["Check which paths<br/>support a shared charge"]
        G["Use the same group costs<br/>in both estimates"]
        H["One weighted batch bound<br/>for every comparison forest"]
        E --> G
        F --> G
        G --> H
    end
    subgraph S3["3 · Execution"]
        I["Produce the forest, LP rows<br/>and seed length in one run"]
        T["Follow one path with<br/>prescribed seed bits"]
        J["Bound arithmetic and bit<br/>costs on one execution"]
        K["Stop a proof replay<br/>for memory use"]
        L["Factor the iteration proof<br/>through a general lemma"]
        M["Rebuild from source and<br/>recheck the proof export"]
        I --> J
        T --> J
        J -.->|recheck| K
        K -.-> L
        L -.-> M
    end
    D --> E
    D --> F
    C --> G
    H --> I
    G --> T
    classDef reuse fill:#dbeafe,stroke:#2563eb,color:#1e3a8a
    classDef candidate fill:#f3e8ff,stroke:#9333ea,color:#581c87
    classDef broken fill:#fee2e2,stroke:#dc2626,color:#991b1b
    classDef turn fill:#fff1cd,stroke:#bf8b24,color:#634300
    classDef verified fill:#dcfce7,stroke:#16a34a,color:#14532d
    class A,B reuse
    class E,F,G,H candidate
    class K broken
    class L turn
    class M verified
```

## Evidence and limits

* Ordinary primal-dual growth provides the sequence of cuts. The comparison uses parity of demand paths on these cuts. The algorithm purchases connections for specified pairs, each represented by its input index. See the [paper](../paper.pdf) and the [signature and deletion proofs](../formal/RP/SF85/FullDelete.lean).
* A global basis alone gives no short list for each row under the rule that a subfamily may use only its own lists. The [list construction](../formal/RP/Ticket/Matrix.lean#L72) allows a choice after the lists are fixed. The [shared path calculation](../formal/RP/SF85/SharedWindow.lean#L65) tracks which paths have access to paid edges. The [selection rule](../formal/RP/SF85/Compression.lean#L34) uses public data. The [uniform bound](../formal/RP/SF85/UniformBound.lean) applies to the weighted sum over the selected batches.
* The deterministic recursion uses batches. To draw a sample, a separate program uses the original individual orders. The [joint declaration](../formal/RP/Tempo/SyncFinal.lean#L71) links the two. An external recheck of an earlier proof was stopped for memory use. Factoring one induction in the [price update proof](../formal/RP/Tempo/SyncClip.lean#L64) preserved the original statement types. The [verification record](../verification.md) covers the revised version.

This is a retrospective account of selected dependencies and checks. The intermediate chronology comes from the research team's records. The linked files let readers verify the final construction. No claim of priority or human review is made.
