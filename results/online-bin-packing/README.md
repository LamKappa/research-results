# Online bin packing

In **Online Bin Packing with Dispatch Deadlines (OBP-DD)** an item reveals its size and deadline on arrival. Assignment to a unit bin is immediate and irrevocable. At a tie, arrivals are processed in input order before dispatch. Each bin leaves by its earliest deadline. The objective counts all bins used.

| Paper | Model | Status |
| --- | --- | --- |
| [Optimal Rules for Online Bin Packing with Dispatch Deadlines](dispatch-deadlines/README.md) | Deterministic rules with no advance knowledge of input length | v1 · AI research candidate |

## Absolute and asymptotic ratios

| Rule | Ratio | Scope |
| --- | ---: | --- |
| Best possible deterministic rule | 16/7 | May deliberately open a new bin or dispatch early |
| First-Fit | 16/7 | Oldest feasible bin |
| Three priority classes | 16/7 | Classify by the minimum item using cutoffs 2/9 and 1/3, with arbitrary ties inside a class |
| Earliest-Fit | 7/3 | Earliest deadline before insertion, with arbitrary ties |
| Best-Fit | 27/10 | Fullest feasible bin, with the oldest bin first on ties |

[Chiang, Hon, Iwama and Yang, ISAAC 2026](https://doi.org/10.4230/LIPIcs.ISAAC.2026.24) proved the First-Fit bound and a general deterministic lower bound of 11/5. Theorem 1 raises the lower bound for all deterministic rules to 16/7. Theorem 2 gives a test for optimality within a family of fixed pairwise comparisons.

**Best-Fit credit.** A contributor recalls that Chiang et al. announced the tight value 27/10 at their [ISAAC 2026 Best Paper Award Presentation](https://www.algo-door.com/isaac2026/program.html). The program identifies the talk. The numerical attribution comes from that recollection. This paper gives a proof and Lean verification developed with the value known, without claiming priority or a different proof.

[Paper](dispatch-deadlines/paper.pdf) · [Source](dispatch-deadlines/paper.tex) · [Lean statements](dispatch-deadlines/formal/Candidate.lean) · [Verification](dispatch-deadlines/verification.md) · [History](dispatch-deadlines/CHANGELOG.md)
