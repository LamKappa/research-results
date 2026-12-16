# Real 3SUM on the additive Real RAM

The additive Real RAM uses short words for control and addresses and charges one step for each exact real addition, subtraction and comparison, including every doubling. **We claim no corresponding time bounds for an $O(\log n)$-bit Word RAM or a model that charges by coefficient length.**

Both searches use the same counting method. Solid arrows show how the work developed. Dashed arrows mark changes prompted by cost or verification checks.

```mermaid
flowchart TD
    subgraph S1["1 · Counting on the additive Real RAM"]
        Sum["One weighted total<br/>via shared shifts"]
        Blocks["Open windows on<br/>sorted block pairs"]
        Code["Behrend-style row codes<br/>and request slots"]
        List["List all candidate positions"]
        Entries["P · Recover signed entries<br/>by exact comparisons"]
        Cost["Dense windows can make<br/>the list too large"]
        Count["Count positions in prefixes"]
        Sum -->|separate requests| Code
        Code --> Entries
        Blocks --> List
        List --> Cost
        Entries --> Count
        Cost -.-> Count
        Blocks -->|retain windows| Count
    end
    subgraph S2["2 · Choosing a cut"]
        Pivot["Las Vegas · Propose ranks<br/>with a shared word"]
        Pairs["Deterministic · Choose<br/>a scale from close pairs"]
        Rand["R · Cap random rounds<br/>and clean up if needed"]
        Det["D · Use a point or test<br/>the whole cell for a gap"]
        Pivot --> Rand
        Pairs --> Det
    end
    subgraph S3["3 · RAM time"]
        First["v1 · Witnesses and<br/>finite costs in Lean"]
        Charge["Relate ticks to RAM steps<br/>on the same run"]
        Fair["R · Uniform prefixes<br/>from independent fair bits"]
        Final["v2 · Real RAM time<br/>bounds in Lean"]
        First -.-> Charge
        First -.-> Fair
        Charge --> Final
        Fair --> Final
    end
    Count --> Pivot
    Count --> Pairs
    Rand --> S3
    Det --> S3
    classDef reuse fill:#dbeafe,stroke:#2563eb,color:#1e3a8a
    classDef candidate fill:#f3e8ff,stroke:#9333ea,color:#581c87
    classDef broken fill:#fee2e2,stroke:#dc2626,color:#991b1b
    classDef turn fill:#fff1cd,stroke:#bf8b24,color:#634300
    classDef verified fill:#dcfce7,stroke:#16a34a,color:#14532d
    class Sum,Blocks reuse
    class List candidate
    class Cost broken
    class Count,Charge,Fair turn
    class First,Final verified
```

## Evidence

**Team retrospective.** We kept the shared shifts from a method that returned one weighted sum. The cost of listing candidates in dense windows led us to use prefix counts for selection. The links below document the adopted methods. The two branches imply no order of discovery.

**Paper v1.** [Sections 3–6](https://github.com/LamKappa/research-results/blob/c445d219781e87a60e66db52ad76e2c4ea5d7dfd/results/3sum/real-ram/paper.tex#L233-L661) show how Lemma P isolates requested entries and supplies the counts. The additive Real RAM charges each doubling and allows long coefficients in real registers. [The Las Vegas search](https://github.com/LamKappa/research-results/blob/c445d219781e87a60e66db52ad76e2c4ea5d7dfd/results/3sum/real-ram/paper.tex#L664-L735) shares a fresh word across all windows in a round. A rejected proposal leaves its window unchanged. Bounded cleanup guarantees termination on every bit stream. [The deterministic search](https://github.com/LamKappa/research-results/blob/c445d219781e87a60e66db52ad76e2c4ea5d7dfd/results/3sum/real-ram/paper.tex#L807-L1077) checks the entire cell before using a virtual cut. Only actual positions can supply witnesses. [Section 11](https://github.com/LamKappa/research-results/blob/c445d219781e87a60e66db52ad76e2c4ea5d7dfd/results/3sum/real-ram/paper.tex#L1080-L1129) separates three distinct indices with two bit positions for the one-list reduction S.

**Lean evidence v2.** [Page 18 of v1](https://github.com/LamKappa/research-results/blob/c445d219781e87a60e66db52ad76e2c4ea5d7dfd/results/3sum/real-ram/paper.tex#L1284-L1307) left the RAM simulation, fair-bit interpretation and asymptotic conversions on paper. The [v2 proofs](https://github.com/LamKappa/research-results/blob/f0e8eca6fedb8988753d719473562d1bb40fc1ea/results/3sum/real-ram/formal/RealT4/PaperTime.lean#L131-L170) charge the run that returns the answers. They bound the mean over fair prefixes for R and the worst-case time for D. See [R, D and S](https://github.com/LamKappa/research-results/blob/f0e8eca6fedb8988753d719473562d1bb40fc1ea/results/3sum/real-ram/formal/RealT4/Paper.lean#L8-L22), [P](https://github.com/LamKappa/research-results/blob/f0e8eca6fedb8988753d719473562d1bb40fc1ea/results/3sum/real-ram/formal/RealT4/PrescribedRam.lean#L19-L47) and the [verification record](https://github.com/LamKappa/research-results/blob/f0e8eca6fedb8988753d719473562d1bb40fc1ea/results/3sum/real-ram/verification.md#proof-paths-and-limits).

AI research candidate. No human proof review is claimed. The original text and diagram are available under [CC BY 4.0](../licenses/CC-BY-4.0.txt).
