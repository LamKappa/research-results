# A 2.19-Competitive Algorithm for Closed Online TSP with Known Locations

**Research path · online-rtsp/known-locations/v1 · AI research candidate**

We studied closed Online RTSP with known locations, known nonpreemptive service times including zero, and release times revealed online. Solid arrows show technical dependencies or a step we retained. Dashed arrows show feedback that changed an implementation. The stages summarize project records and assign no priority.

```mermaid
flowchart TD
    subgraph S1["1 · Reconnect after observing releases"]
        A["Choose contacts at<br/>two geometric scales"]
        B["Keep crossings of<br/>nested cuts"]
        C["Reconnect remaining<br/>representatives"]
        D["Charge late work and<br/>the return tour together"]
        A --> C
        B --> C
        C --> D
    end
    subgraph S2["2 · Plan visits"]
        E["Reconsider a group<br/>after a paid trial"]
        F["Choose both paths<br/>at one junction"]
        G["Test four batches on<br/>one observed prefix"]
        H["Price a second connection<br/>on the remaining marks"]
        J["Fix both prices, then<br/>assign timed visits"]
        E --> G
        F --> G
        G --> J
        H --> J
    end
    subgraph S3["3 · Check execution and cost"]
        K["Implement the ordered<br/>paths and prices"]
        L["Direct recursion<br/>repeats prefixes"]
        M["Cache one level<br/>for the next"]
        N["Match charged travel<br/>to physical stops"]
        P["Lean checks T1 for<br/>the fixed policy"]
        K --> L
        L -.->|review| M
        K --> N
        M --> P
        N --> P
    end
    D --> E
    D --> F
    J --> S3
    classDef reuse fill:#dbeafe,stroke:#2563eb,color:#1e3a8a
    classDef candidate fill:#f3e8ff,stroke:#9333ea,color:#581c87
    classDef broken fill:#fee2e2,stroke:#dc2626,color:#991b1b
    classDef turn fill:#fff1cd,stroke:#bf8b24,color:#634300
    classDef verified fill:#dcfce7,stroke:#16a34a,color:#14532d
    class A,B reuse
    class E,F,G,K candidate
    class L broken
    class H,J,M turn
    class P verified
```

## Evidence

* **Which costs share an optimal suffix?** We used the bounded interfaces and nested cuts of [Traub, Vygen and Zenklusen, Theorem 17](https://arxiv.org/abs/1907.10376v1) as a starting point for the path tables. Two geometric scales supply contacts. A tree-length bound that holds on every subset of the representatives allows a fresh tour after service. The prefix joined to the optimal suffix then pays for outstanding work and reconnection together. See [Sections 3–4 and Appendix A](../paper.pdf).
* **What changed at the decision?** An earlier design fixed a visit's duration in advance. We introduced [a fresh decision after realized savings](../formal/Candidate/HoldAgain.lean#L11). An earlier design already used a common junction and four batches to test actions along one observed history. We then added a second connection on the remaining marks. Both costs must hold on [the same pair of paths](../formal/Candidate/PriceOffers.lean). The four batches summarize costs. At most three centers provide extra readings on the outward path. Before a trial the controller can commit to starting the timed list at a later center. See [the actual assignments](../formal/Candidate/StopAssignments.lean) and [the prefix proof](../formal/Candidate/RealDecision.lean).
* **What did the checks change?** Expanding the mathematical recurrence literally could repeat prefix computations exponentially. The implementation [stores a level](../formal/Candidate/PrefixProgram.lean#L51) and [reads it to build the next](../formal/Candidate/PrefixStorage.lean#L35). We distinguished time spent from realized gain in [the stay calculation](../formal/Candidate/FifthCurve.lean#L46) and retained [service duties](../formal/Candidate/StageJobs.lean) outside the timed list. A separate argument [projects visits to real nonpreemptive jobs](../formal/Candidate/Projection.lean).
* **Endpoint.** The [two final declarations](../formal/Candidate/SealD.lean) concern the same policy. The [verification record](../verification.md) gives the scope and limitations of the checks. The chronology above is retrospective. The cited source files document the resulting mechanisms and the proof, without reproducing private development records.
