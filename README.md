# Research notes

[AI research paths](RESEARCH.md) · Technical dependencies, changes of approach and verification milestones.

Selected AI-generated arguments in theoretical computer science and combinatorial optimization. The notes are shared for scrutiny, reuse and correction.

**Review status** · These are AI research candidates curated by LamKappa. Each entry describes how the argument was developed, what AI reviewers checked and which claims have formal proofs. No human proof review or peer review is claimed.

## Min-plus convolution

**[Integer Min-Plus Convolution with Unbounded Integer Registers](results/min-plus-convolution/integer-registers/README.md)**

For two signed binary arrays, find the minimum sum of two entries for every index sum. This version of **MinConv** returns the values, original-index witnesses and exact tie counts. The algorithm keeps one winner per block and index sum, then counts again at full precision to catch late ties.

With unit-cost addition, subtraction and comparison on unbounded integer registers, the deterministic algorithm in Theorem A runs in $L^{3/2+o(1)}\mathrm{poly}(B)$ worst-case time. Here $L$ is the total length and $B$ covers input and address widths. Theorem B gives $O((L+1)^{3/2}\mathrm{poly}(B))$ time. Both bounds have Lean proofs. Neither result gives this time on a short-word Word RAM or for arbitrary real inputs.

[Paper (PDF, 11 pages)](results/min-plus-convolution/integer-registers/paper.pdf) · [LaTeX](results/min-plus-convolution/integer-registers/paper.tex) · [AI research path](results/min-plus-convolution/README.md#ai-research-path) · [Lean A](results/min-plus-convolution/integer-registers/formal/Evidence/TheoremA.lean#L81) · [Lean B](results/min-plus-convolution/integer-registers/formal/Evidence/TheoremB.lean#L16) · [Time bounds and proof coverage](results/min-plus-convolution/README.md)

## 3SUM on the additive Real RAM

**[Real 3SUM on the Additive Real RAM via Prescribed Matrix Entries](results/3sum/real-ram/README.md)**

**Additive Real RAM only.** Exact real addition, subtraction and comparison have unit cost. Control and addresses use short words. Every doubling is charged, yet a real register can hold a coefficient of polynomial bit length. The proof gives no such bounds on the Word RAM or under coefficient-length costs.

For every target in a third list, find a pair from the first two real lists with that sum. Return the original indices or report that no pair exists. On this Real RAM, the Las Vegas algorithm takes $n^{3/2}\exp(O(\sqrt{\log n}))$ expected time per input and the deterministic algorithm takes $n^{5/3}\exp(O(\sqrt{\log n}))$ worst-case time.

[Paper (PDF, 18 pages)](results/3sum/real-ram/paper.pdf) · [Hexagon 2612.02188v1](https://hexagonmath.org/2612.02188v1) · [LaTeX](results/3sum/real-ram/paper.tex) · [AI research path](results/3sum/README.md#ai-research-path) · [Lean proofs of R, D and S](results/3sum/real-ram/formal/RealT4/Paper.lean) · [Lemma P](results/3sum/real-ram/formal/RealT4/PrescribedRam.lean#L39) · [Real-All-Nums-3SUM and the cost model](results/3sum/README.md)

## Online bin packing

**[Optimal Rules for Online Bin Packing with Dispatch Deadlines](results/online-bin-packing/dispatch-deadlines/README.md)**

First-Fit is optimal among deterministic algorithms for OBP-DD at every item size cap. A cap just above **1/3** leaves the unrestricted ratio **16/7** unchanged. At **1/3** the ratio drops to **29/13**. The [parametric analysis for bounded item sizes](results/online-bin-packing/README.md#bounded-item-sizes) gives the full curve. The paper also shows how three priority classes suffice on unrestricted inputs.

[Paper (PDF, 19 pages)](results/online-bin-packing/dispatch-deadlines/paper.pdf) · [LaTeX](results/online-bin-packing/dispatch-deadlines/paper.tex) · [AI research path](results/online-bin-packing/README.md#ai-research-path) · [Lean proofs of Theorems 1–7](results/online-bin-packing/dispatch-deadlines/formal/Candidate/Dispatch.lean) · [Results and prior work](results/online-bin-packing/README.md)

## Steiner tree

**[A 1.385-Approximation for Steiner Tree](results/steiner-tree/approximation/README.md)**

The Steiner problem in graphs asks for a minimum-cost tree connecting a specified set of terminals. Other vertices may be used. For undirected graphs with nonnegative rational costs, the paper gives a deterministic polynomial-time algorithm with a guarantee strictly below 1.385 at positive optimum. The same tree satisfies the bound against the hypergraphic partition LP.

[Paper (PDF, 25 pages)](results/steiner-tree/approximation/paper.pdf) · [Hexagon 2612.02662v1](https://hexagonmath.org/2612.02662v1) · [LaTeX](results/steiner-tree/approximation/paper.tex) · [AI research path](results/steiner-tree/README.md#ai-research-path) · [Lean theorem](results/steiner-tree/approximation/formal/ST/Addendum/Readback.lean#L48) · [Certificate checker](results/steiner-tree/approximation/check_certificate.py) · [Model and verification](results/steiner-tree/README.md)

## Steiner forests

**[A 1.6885-Approximation for Steiner Forest](results/steiner-forests/approximation/README.md)** · AI research candidate

General prescribed-pair Steiner Forest (minimum-cost requirement join) with nonnegative rational edge costs. Deterministic polynomial-time 1.6885; LP guarantee for the generated cost-dependent relaxation, not the standard demand-cut LP. [PDF](results/steiner-forests/approximation/paper.pdf) · [TeX](results/steiner-forests/approximation/paper.tex) · [Lean statement map](results/steiner-forests/approximation/verification/theorems.md).

**[Witness Exchanges for Steiner Forests with Component or Facility Budgets](results/steiner-forests/paper/README.md)**

[Read the paper (PDF, 15 pages)](results/steiner-forests/paper/paper.pdf) · [LaTeX source](results/steiner-forests/paper/paper.tex) · [AI research path](results/steiner-forests/README.md#ai-research-path) · [Compare the models](results/steiner-forests/README.md)

| Research note | Problem and contribution |
| --- | --- |
| [k-Sum-of-Steiner (minimum q-Steiner forest)](results/steiner-forests/k-sum/README.md) | Find a minimum-cost Steiner forest with exactly k components covering all terminals, with a terminal in each component and no prescribed demand pairs. The approximation algorithm also returns a dual lower bound. |
| [k-median Steiner forest](results/steiner-forests/k-median/README.md) | Facility location with a strict facility budget and opening costs. Every client must reach an open facility through the purchased network. |

**[Lean 4 proofs for both problems](results/steiner-forests/paper/formal/README.md)** · [Main statements](results/steiner-forests/paper/formal/Steiner.lean) · [Verification record](results/steiner-forests/paper/verification.md)

The paper’s v2 release covers K1, K2, F1 and F2. For the two approximation algorithms, the Lean proofs count steps from the input bits to the complete output. The [guide](results/steiner-forests/paper/formal/README.md#how-the-proofs-differ-from-the-manuscript) explains where the algorithms and proofs differ from the manuscript.

In clustering terms, the first problem partitions the terminals into k nonempty groups to minimize the sum of the minimum Steiner tree costs. The name *minimum weight k-Steiner forest* here refers to the component-count version.

The facility model extends the zero-opening-cost setting in [Lai and Xu, *Improved algorithms for joint optimization of facility locations and network connections*](https://doi.org/10.1016/j.ejor.2015.10.003).

## Scope and verification

Each entry specifies the claim and model and links to a complete argument, a verification record, a short AI disclosure and the terms for reuse. The verification record separates a mathematical argument from what a small executable check can establish.

## Credit and corrections

A model's output alone cannot establish correctness or originality. How quickly it produced an argument says little about the difficulty of the problem or the value of earlier work. No priority claim is intended.

Cite the specific note and version. The repository citation describes the catalog. [Reuse terms](LICENSE.md) vary by material. See each entry for the license covering its Lean sources and build files.

Please [report an error or missing reference](https://github.com/LamKappa/research-results/issues) with the tag, claim ID and first disputed step. For sensitive matters, request a private channel without posting details. Substantive corrections will be linked from the affected problem page and recorded in the release history.
