# Online bin packing

In **Online Bin Packing with Dispatch Deadlines (OBP-DD)** an item reveals its size and deadline on arrival. Assignment to a unit bin is immediate and irrevocable. At a tie, arrivals are processed in input order before dispatch. Each bin leaves by its earliest deadline. The objective counts all bins used.

| Paper | Model | Status |
| --- | --- | --- |
| [Optimal Rules for Online Bin Packing with Dispatch Deadlines](dispatch-deadlines/README.md) | Deterministic rules with no advance knowledge of input length | Web v5 · v4 Lean evidence · [v2 paper](https://github.com/LamKappa/research-results/releases/tag/online-bin-packing/dispatch-deadlines/v2) · AI research candidate |

**Evidence v4.** The [seven theorem statements and Lemma 1](dispatch-deadlines/formal/Candidate/Dispatch.lean) now have direct Lean proofs. The [dispatch model](dispatch-deadlines/formal/Candidate/Dispatch/Model.lean) tracks when each bin leaves. A policy may dispatch early, but it cannot put a later item into a bin that has already left. Theorems 1 and 7 include this freedom in the lower bound. The [verification record](dispatch-deadlines/verification.md) explains how both representations preserve the bin count.

## Bounded item sizes

Suppose every item has size at most $\eta$, where $0<\eta\le 1$. The **same First-Fit rule** attains the best possible absolute and asymptotic competitive ratios at every cap. Theorem 7 gives their common value

$$
R(\eta)=2+\frac{r}{r^2+r+1},\qquad r=\max(2,\lfloor 1/\eta\rfloor).
$$

| Cap on every item | Optimal deterministic ratio |
| --- | --- |
| $1/3 < \eta \le 1$ | $16/7$ |
| $1/4 < \eta \le 1/3$ | $29/13$ |
| $1/5 < \eta \le 1/4$ | $46/21$ |

The lower bound holds even for rules that know the cap, open new bins voluntarily or dispatch early. The parametric guarantee restricts the **entire input**. Theorem 3 asks a separate question about how a rule handles small items when large items can still arrive.

The [paper](dispatch-deadlines/paper.pdf) gives the curve in Section 8 (p. 13) and the adversary in Appendix C (pp. 17–18). The [Lean statement](dispatch-deadlines/formal/Param/Statement.lean) and [proof](dispatch-deadlines/formal/Param/Sharp.lean) specify both bounds and their quantifiers.

## Unrestricted inputs

The following absolute and asymptotic ratios apply when items may have any size up to one.

| Rule | Ratio | Scope |
| --- | ---: | --- |
| Best possible deterministic rule | 16/7 | May deliberately open a new bin or dispatch early |
| First-Fit | 16/7 | Oldest feasible bin |
| Three priority classes | 16/7 | Classify by the minimum item using cutoffs 2/9 and 1/3, with arbitrary ties inside a class |
| Earliest-Fit | 7/3 | Earliest deadline before insertion, with arbitrary ties |
| Best-Fit | 27/10 | Fullest feasible bin, with the oldest bin first on ties |

[Chiang, Hon, Iwama and Yang, ISAAC 2026](https://doi.org/10.4230/LIPIcs.ISAAC.2026.24) proved the First-Fit bound and a general deterministic lower bound of 11/5. Theorem 1 raises the lower bound for all deterministic rules to 16/7. Theorem 2 gives a test for optimality within a family of fixed pairwise comparisons.

**Best-Fit credit.** A contributor recalls that Chiang et al. announced the tight value 27/10 at their [ISAAC 2026 Best Paper Award Presentation](https://www.algo-door.com/isaac2026/program.html). The program identifies the talk. The numerical attribution comes from that recollection. This paper gives a proof and Lean verification developed with the value known, without claiming priority or a different proof.

[Paper](dispatch-deadlines/paper.pdf) · [Hexagon 2612.03502v1](https://hexagonmath.org/2612.03502v1) · [Source](dispatch-deadlines/paper.tex) · [Lean statements](dispatch-deadlines/formal/Candidate/Dispatch.lean) · [Verification](dispatch-deadlines/verification.md) · [History](dispatch-deadlines/CHANGELOG.md)

## AI research path

[Research record and sources](dispatch-deadlines/research/route.md) · [Paper](dispatch-deadlines/paper.pdf) · [Verification](dispatch-deadlines/verification.md)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/research/online-bin-packing/dispatch-deadlines/77a1d5a0e0e48ed8-dark.png">
  <img src="../../assets/research/online-bin-packing/dispatch-deadlines/77a1d5a0e0e48ed8-light.png" alt="Research path for Optimal Rules for Online Bin Packing with Dispatch Deadlines">
</picture>

[All research paths](../../RESEARCH.md)
