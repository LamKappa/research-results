# Research notes

**Algorithms and combinatorial optimization** · [Research paths](RESEARCH.md) · [Verification and credit](#verification-and-credit)

Sixteen entries in fifteen papers. Each result is an AI research candidate with a versioned proof and verification record.

| Problem | Main result | Paper | Evidence |
| :--- | :--- | :---: | :---: |
| **[Steiner Forest · deterministic](#a-cost-dependent-lp-bound-for-the-16563-approximation-to-steiner-forest)** | **1.6563** against a cost-dependent LP | [PDF](results/steiner-forests/integer-optimum/paper.pdf) | [Lean · 1.1](results/steiner-forests/integer-optimum/formal/RP/SF165LP/Result.lean#L44) |
| **[Steiner Forest · single-path sampling](#a-167835-approximation-for-steiner-forest)** | **1.67835** in expectation against integer OPT | [PDF](results/steiner-forests/approximation/paper.pdf) | [Lean · B](results/steiner-forests/approximation/formal/RP/SF167/Ratio.lean#L30) |
| **[Steiner Forest exchanges](#a-linear-lower-bound-on-improving-exchanges-in-steiner-forest)** | A cheaper solution can require **linearly many changes** | [PDF](results/steiner-forests/linear-exchanges/paper.pdf) | [Lean · A–D](results/steiner-forests/linear-exchanges/verification/theorems.md) |
| **[k-Sum-of-Steiner](#k-sum-of-steiner)** | **ln 4 + ε** for exactly k terminal trees | [Joint PDF](results/steiner-forests/paper/paper.pdf) | [Lean · K1](results/steiner-forests/paper/formal/Steiner.lean#L92) |
| **[k-median Steiner forest](#k-median-steiner-forest)** | Total ≤ (ln 4 + ε)C<sup>∗</sup> + F<sup>∗</sup> | [Joint PDF](results/steiner-forests/paper/paper.pdf) | [Lean · F1](results/steiner-forests/paper/formal/Steiner.lean#L151) |
| **[Steiner Tree · integer optimum](#a-2318-approximation-for-steiner-tree)** | **23/18** with strict inequality for positive OPT | [PDF](results/steiner-tree/group-rounding/paper.pdf) | [Lean · Main](results/steiner-tree/group-rounding/formal/DD/Finish.lean#L49) |
| **[Steiner Tree · partition LP](#a-1385-approximation-for-steiner-tree)** | **1.385** against the partition LP | [PDF](results/steiner-tree/approximation/paper.pdf) | [Lean · Theorem](results/steiner-tree/approximation/formal/ST/Addendum/Readback.lean#L48) |
| **[Offline release-time TSP](#a-2087-approximation-for-closed-offline-tsp-with-release-times-and-service-durations)** | **2.087** approximation with known release times and service durations | [PDF](results/offline-rtsp/three-windows/paper.pdf) | [Lean · T1](results/offline-rtsp/three-windows/formal/Candidate/Offline2087/Final.lean#L74) |
| **[Online TSP · unknown locations](#a-52-competitive-algorithm-for-closed-online-tsp-with-unknown-locations)** | **5/2** deterministic on every finite input | [PDF](results/online-tsp/unknown-locations/paper.pdf) | [Lean · Theorem 1.1](results/online-tsp/unknown-locations/formal/Result.lean#L75) |
| **[Online TSP · known locations, deterministic](#a-219-competitive-algorithm-for-closed-online-tsp-with-known-locations)** | **2.19** on every input | [PDF](results/online-rtsp/known-locations/paper.pdf) | [Lean · Theorem](results/online-rtsp/known-locations/formal/Candidate/SealD.lean#L9) |
| **[Online TSP · known locations, randomized](#a-randomized-213-competitive-algorithm-for-closed-online-tsp-with-known-locations)** | **2.13 in expectation** for each fixed release schedule | [PDF](results/online-rtsp/known-locations-expected/paper.pdf) | [Checks · Lean incomplete](results/online-rtsp/known-locations-expected/verification.md) |
| **[Online flow time](#online-flow-time-with-finite-lists-of-processing-times)** | **Θ(min(m, μ))** for finite lists of possible job sizes | [PDF](results/online-flow-time/paper/paper.pdf) | [Lean · T1](results/online-flow-time/paper/formal/OFT/Main.lean#L45) |
| **[Online bin packing](#optimal-rules-for-online-bin-packing-with-dispatch-deadlines)** | **16/7** · First-Fit with dispatch deadlines | [PDF](results/online-bin-packing/dispatch-deadlines/paper.pdf) | [Lean · 7 theorems](results/online-bin-packing/dispatch-deadlines/formal/Candidate/Dispatch.lean) |
| **[Integer 3SUM · Word RAM](#deterministic-all-target-integer-3sum-on-the-word-ram-via-rectangular-tensor-rank)** | **O(n<sup>1.8158</sup>)** time with counts, signed sums and witnesses | [PDF](results/3sum/word-ram/paper.pdf) | [Lean · All targets](results/3sum/word-ram/formal/BOne/WordRAM.lean#L20) |
| **[Real 3SUM](#real-3sum-on-the-additive-real-ram-via-prescribed-matrix-entries)** | All-target search on the **additive Real RAM** | [PDF](results/3sum/real-ram/paper.pdf) | [Lean · R, D, S](results/3sum/real-ram/formal/RealT4/Paper.lean) |
| **[Integer MinConv](#integer-min-plus-convolution-with-unbounded-integer-registers)** | Minima and tie counts on **unbounded integer registers** | [PDF](results/min-plus-convolution/integer-registers/paper.pdf) | [Lean · A](results/min-plus-convolution/integer-registers/formal/Evidence/TheoremA.lean#L81) · [B](results/min-plus-convolution/integer-registers/formal/Evidence/TheoremB.lean#L16) |

*The two budget problems share one paper. Each linked title below opens the full result and its version history.*

## [A Cost-Dependent LP Bound for the 1.6563-Approximation to Steiner Forest](results/steiner-forests/integer-optimum/README.md)

**Prescribed pairs.** For the minimum-cost requirement join problem with unit requirements, a deterministic algorithm writes a cost-dependent LP and either returns a forest or reports infeasibility in polynomial bit time. The forest costs at most **1.6563** times the LP minimum, and hence at most 1.6563 times the integer optimum.

[Paper (PDF)](results/steiner-forests/integer-optimum/paper.pdf) · [LaTeX](results/steiner-forests/integer-optimum/paper.tex) · [Lean theorem](results/steiner-forests/integer-optimum/formal/RP/SF165LP/Result.lean#L44) · [Verification](results/steiner-forests/integer-optimum/verification.md) · [Research path](results/steiner-forests/README.md#path-integer-optimum) · [Compare results](results/steiner-forests/README.md)

## [A 1.67835-Approximation for Steiner Forest](results/steiner-forests/approximation/README.md)

**Single-path sampling.** On a feasible instance every seed returns a feasible forest. With a uniform seed, the expected cost is at most **1.67835** times the integer optimum. The earlier deterministic analysis uses a different cost-dependent LP. See [Theorem B](results/steiner-forests/approximation/verification/theorems.md#thm-random) for the seed bound.

[Paper (PDF)](results/steiner-forests/approximation/paper.pdf) · [LaTeX](results/steiner-forests/approximation/paper.tex) · [Lean statement map](results/steiner-forests/approximation/verification/theorems.md) · [Verification](results/steiner-forests/approximation/verification.md) · [Research path](results/steiner-forests/README.md#path-approximation) · [Contributions](results/steiner-forests/approximation/AI.md)

## [A Linear Lower Bound on Improving Exchanges in Steiner Forest](results/steiner-forests/linear-exchanges/README.md)

**Local search.** How much of a particular feasible tree must change before its cost can fall? For every $\varepsilon>0$, there are arbitrarily large instances with a starting tree costing more than $(2-\varepsilon)$ times optimum. Any cheaper solution uses edges from a linear number of distinct stars of a fixed optimum, even if every old edge may be dropped.

The obstruction concerns the size of an exchange from that tree. An algorithm that avoids the starting tree need not encounter it.

[Paper (PDF)](results/steiner-forests/linear-exchanges/paper.pdf) · [LaTeX](results/steiner-forests/linear-exchanges/paper.tex) · [Joint Lean statement](results/steiner-forests/linear-exchanges/formal/RP/Exchange/Subcubic.lean#L72) · [Verification](results/steiner-forests/linear-exchanges/verification.md) · [Research path](results/steiner-forests/README.md#path-linear-exchanges)

## [Witness Exchanges for Steiner Forests with Component or Facility Budgets](results/steiner-forests/paper/README.md)

Both problems allow shared edges and have no prescribed pairs. The [Lean project](results/steiner-forests/paper/formal/README.md) covers both algorithms and documents [differences from the paper](results/steiner-forests/paper/formal/README.md#how-the-proofs-differ-from-the-manuscript).

[Joint paper (PDF)](results/steiner-forests/paper/paper.pdf) · [Hexagon 2612.03282v3](https://hexagonmath.org/2612.03282v3) · [LaTeX](results/steiner-forests/paper/paper.tex) · [Lean statements](results/steiner-forests/paper/formal/Steiner.lean) · [Verification](results/steiner-forests/paper/verification.md) · [Research path](results/steiner-forests/README.md#path-paper) · [Compare models](results/steiner-forests/README.md)

### [k-Sum-of-Steiner](results/steiner-forests/k-sum/README.md)

**Exactly k components.** Cover all terminals with k trees, each containing a terminal. The returned forest costs at most $\ln 4+\varepsilon$ times a certified dual lower bound. This component-count variant is also called *minimum q-Steiner forest* or *minimum weight k-Steiner forest*.

### [k-median Steiner forest](results/steiner-forests/k-median/README.md)

**At most k open facilities.** Connect each client to an open site. For a fixed precision, suppose one optimum pays $C^\ast$ for edges and $F^\ast$ for opening sites. The total cost is at most $(\ln 4+\varepsilon)C^\ast+F^\ast$. This extends the setting without opening costs in [Lai and Xu, *Improved algorithms for joint optimization of facility locations and network connections*](https://doi.org/10.1016/j.ejor.2015.10.003).

## [A 23/18-Approximation for Steiner Tree](results/steiner-tree/group-rounding/README.md)

**Minimum-cost tree spanning the terminals.** On an undirected graph with nonnegative rational edge costs, a deterministic algorithm detects infeasibility or returns a tree of original edges in polynomial bit time. When the optimal tree has positive cost, the returned tree costs strictly less than **23/18** times as much. A zero optimum gives a zero-cost tree.

[Paper (PDF)](results/steiner-tree/group-rounding/paper.pdf) · [LaTeX](results/steiner-tree/group-rounding/paper.tex) · [Lean theorem](results/steiner-tree/group-rounding/formal/DD/Finish.lean#L49) · [Verification](results/steiner-tree/group-rounding/verification.md) · [Research path](results/steiner-tree/README.md#path-group-rounding) · [Compare results](results/steiner-tree/README.md)

## [A 1.385-Approximation for Steiner Tree](results/steiner-tree/approximation/README.md)

**One tree.** The Steiner problem in graphs asks for a tree connecting all terminals, with other vertices allowed. For undirected graphs with nonnegative rational costs, the deterministic algorithm achieves a ratio strictly below **1.385** at positive optimum. The same tree satisfies the bound against the hypergraphic partition LP.

[Paper (PDF)](results/steiner-tree/approximation/paper.pdf) · [Hexagon 2612.02662v3](https://hexagonmath.org/2612.02662v3) · [LaTeX](results/steiner-tree/approximation/paper.tex) · [Certificate checker](results/steiner-tree/approximation/check_certificate.py) · [Verification](results/steiner-tree/README.md) · [Research path](results/steiner-tree/README.md#path-approximation)

## [A 2.087-Approximation for Closed Offline TSP with Release Times and Service Durations](results/offline-rtsp/three-windows/README.md)

**Offline RTSP.** All locations, release times and service durations are known in advance. This closed, symmetric single vehicle scheduling problem on graphs (VSP) allows any number of distinct releases. The vehicle may pass a customer early, but service must start at or after release and run without interruption. The deterministic algorithm returns to the depot within **2.087** times the optimum. With zero service durations this gives the traveling salesman problem with release times (TSPR).

[Paper (PDF)](results/offline-rtsp/three-windows/paper.pdf) · [LaTeX](results/offline-rtsp/three-windows/paper.tex) · [Lean theorem](results/offline-rtsp/three-windows/formal/Candidate/Offline2087/Final.lean#L74) · [Verification](results/offline-rtsp/three-windows/verification.md) · [Research path](results/offline-rtsp/README.md#ai-research-path) · [Model and prior work](results/offline-rtsp/README.md)

## [A 5/2-Competitive Algorithm for Closed Online TSP with Unknown Locations](results/online-tsp/unknown-locations/README.md)

**Unknown locations.** Each request reveals its location at release. The server gets no advance count or final signal. Service is instantaneous and the server must return to the depot.

For this closed online traveling salesman problem (OLTSP), the return requirement matches the homing objective (H-OLTSP). A deterministic algorithm achieves **5/2** on arbitrary finite inputs in polynomial total bit time. A static approximation ratio ρ yields 1 + ρ under the paper's assumptions. A separate **29/12** guarantee requires at most two distinct release times.

[Paper (PDF)](results/online-tsp/unknown-locations/paper.pdf) · [Hexagon 2612.07079v3](https://hexagonmath.org/2612.07079v3) · [LaTeX](results/online-tsp/unknown-locations/paper.tex) · [Lean theorem](results/online-tsp/unknown-locations/formal/Result.lean#L75) · [Verification](results/online-tsp/unknown-locations/verification.md) · [Research path](results/online-tsp/README.md#ai-research-path) · [Model and prior work](results/online-tsp/README.md)

## [A 2.19-Competitive Algorithm for Closed Online TSP with Known Locations](results/online-rtsp/known-locations/README.md)

**Known locations.** The server starts with every customer location and service duration. Customers reveal their release times as they become available. A service cannot be interrupted. The server must return to the depot.

For this closed online release-time TSP (Online RTSP), a deterministic algorithm finishes within **2.19** times the offline optimum on every input, with polynomial total bit complexity. Zero service times give the closed version of OLTSP-L.

[Paper (PDF)](results/online-rtsp/known-locations/paper.pdf) · [LaTeX](results/online-rtsp/known-locations/paper.tex) · [Lean theorem](results/online-rtsp/known-locations/formal/Candidate/SealD.lean#L9) · [Verification](results/online-rtsp/known-locations/verification.md) · [Research path](results/online-rtsp/README.md#path-known-locations) · [Model and prior work](results/online-rtsp/README.md)

## [A Randomized 2.13-Competitive Algorithm for Closed Online TSP with Known Locations](results/online-rtsp/known-locations-expected/README.md)

**Known locations, randomized policy.** The vehicle knows every location and nonpreemptive service duration. Release times are disclosed online. For every release schedule fixed before the private random bits are drawn, the expected completion time including the final return is at most **2.13** times the offline optimum.

The algorithm uses at most **256 private fair bits**. Each tape gives a feasible closed trip in polynomial total bit time. The 2.13 bound is an expectation, so the deterministic **2.19** guarantee remains a separate result. Lean formalization is incomplete.

[Paper (PDF)](results/online-rtsp/known-locations-expected/paper.pdf) · [LaTeX](results/online-rtsp/known-locations-expected/paper.tex) · [Proof and checks](results/online-rtsp/known-locations-expected/verification.md) · [Certificates](results/online-rtsp/known-locations-expected/certificate-guide.md) · [Research path](results/online-rtsp/README.md#path-known-locations-expected) · [Model and prior work](results/online-rtsp/README.md)

## [Online Flow Time with Finite Lists of Processing Times](results/online-flow-time/paper/README.md)

**One machine, uncertain job sizes.** Each job discloses a finite list of possible processing times when it arrives. The machine can preempt jobs. The objective is total flow time, the sum of times from arrival to completion.

If each list has at most **m** entries and the ratio of its largest to smallest entry is at most **μ**, the optimal deterministic and randomized competitive ratios both have order **min(m, μ)**. The algorithm needs neither bound in advance. For **operation flow time scheduling** with **gradually revealed jobs**, only the current operation is visible. The competitive ratio grows at most linearly with the number of operations per job.

[Paper (PDF)](results/online-flow-time/paper/paper.pdf) · [Earlier text · Hexagon 2612.07077v1](https://hexagonmath.org/2612.07077v1) · [LaTeX](results/online-flow-time/paper/paper.tex) · [Lean theorem](results/online-flow-time/paper/formal/OFT/Main.lean#L45) · [Verification](results/online-flow-time/paper/verification.md) · [Research path](results/online-flow-time/README.md#ai-research-path) · [Model and prior work](results/online-flow-time/README.md)

## [Optimal Rules for Online Bin Packing with Dispatch Deadlines](results/online-bin-packing/dispatch-deadlines/README.md)

**Online decisions.** First-Fit is optimal among deterministic rules for OBP-DD at every item size cap. The unrestricted competitive ratio is **16/7**. It stays there for caps just above **1/3** and drops to **29/13** at **1/3**. The [parametric analysis for bounded item sizes](results/online-bin-packing/README.md#bounded-item-sizes) gives the full curve.

[Paper (PDF)](results/online-bin-packing/dispatch-deadlines/paper.pdf) · [Hexagon 2612.03502v3](https://hexagonmath.org/2612.03502v3) · [LaTeX](results/online-bin-packing/dispatch-deadlines/paper.tex) · [Verification](results/online-bin-packing/dispatch-deadlines/verification.md) · [Research path](results/online-bin-packing/README.md#ai-research-path) · [Prior work](results/online-bin-packing/README.md)

## [Deterministic All-Target Integer 3SUM on the Word RAM via Rectangular Tensor Rank](results/3sum/word-ram/README.md)

**Short-word Word RAM.** For every target position in three integer lists, one deterministic run returns the number of matching index pairs, the sum of their signed weight products and a witness when a match exists. The keys and weights are polynomially bounded integers. The program uses no Real RAM operations.

The worst-case bounds are $O(n^{1.8158})$ time and $O(n^{1.62883})$ writable words, including output. A separate program handles the single-list version with three distinct indices under the same bounds.

[Paper (PDF)](results/3sum/word-ram/paper.pdf) · [Hexagon 2612.05326v4](https://hexagonmath.org/2612.05326v4) · [LaTeX](results/3sum/word-ram/paper.tex) · [Lean theorem](results/3sum/word-ram/formal/BOne/WordRAM.lean#L20) · [Verification](results/3sum/word-ram/verification.md) · [Research path](results/3sum/README.md#path-word-ram) · [Compare results](results/3sum/README.md) · [Earlier W1 paper on Hexagon](https://hexagonmath.org/2612.05326v1)

## [Real 3SUM on the Additive Real RAM via Prescribed Matrix Entries](results/3sum/real-ram/README.md)

**Additive Real RAM only.** Real addition, subtraction and comparison cost one step. Control and addresses use short words, but real registers can hold long coefficients. These bounds do not carry over to the Word RAM by the same argument.

For every target, return original indices of a matching pair or report that none exists. The Las Vegas algorithm takes $n^{3/2}\exp(O(\sqrt{\log n}))$ expected time per input. The deterministic algorithm takes $n^{5/3}\exp(O(\sqrt{\log n}))$ worst-case time.

[Paper (PDF)](results/3sum/real-ram/paper.pdf) · [Hexagon 2612.02188v3](https://hexagonmath.org/2612.02188v3) · [LaTeX](results/3sum/real-ram/paper.tex) · [Lemma P](results/3sum/real-ram/formal/RealT4/PrescribedRam.lean#L39) · [Research path](results/3sum/README.md#path-real-ram) · [Real-All-Nums-3SUM and model](results/3sum/README.md)

## [Integer Min-Plus Convolution with Unbounded Integer Registers](results/min-plus-convolution/integer-registers/README.md)

**Unbounded integer registers.** For two signed binary arrays, MinConv returns a minimum, an original-index witness and the exact tie count for every index sum. Addition, subtraction and comparison on the auxiliary registers have unit cost. Ordinary work is charged by bit length. The bounds do not extend by this argument to a short-word Word RAM or arbitrary real inputs.

For total length $L$ and width parameter $B$ covering input and address lengths, Theorem B gives deterministic worst-case time $O((L+1)^{3/2}\mathrm{poly}(B))$.

[Paper (PDF)](results/min-plus-convolution/integer-registers/paper.pdf) · [Hexagon 2612.05420v3](https://hexagonmath.org/2612.05420v3) · [LaTeX](results/min-plus-convolution/integer-registers/paper.tex) · [Verification](results/min-plus-convolution/integer-registers/verification.md) · [Research path](results/min-plus-convolution/README.md#ai-research-path) · [Both time bounds](results/min-plus-convolution/README.md)

## Verification and credit

**Human review.** As of 1 January 2027, the human contributor has reviewed and understood the main approach or construction in each paper. The depth of understanding can vary across arguments. Each result links to the relevant proof and verification record.

These are AI research candidates curated by LamKappa. Contributions vary by paper. Each record separates the mathematical argument, formal coverage and independent checks. No complete human proof review, peer review or priority is claimed. A model run alone cannot establish correctness, originality or the difficulty of a problem.

Cite the specific paper and version. [Reuse terms](LICENSE.md) vary by material. [Report errors or missing references](https://github.com/LamKappa/research-results/issues) with the tag, claim ID and first disputed step. For sensitive matters, request a private channel without posting details.
