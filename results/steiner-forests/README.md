# Steiner forests

## Prescribed pairs and the LP guarantee

**[A Cost-Dependent LP Bound for the 1.6563-Approximation to Steiner Forest](integer-optimum/README.md)** · v3 · Manuscript 2.4 · AI research candidate

[Paper (PDF)](integer-optimum/paper.pdf) · [LaTeX](integer-optimum/paper.tex) · [Lean theorem](integer-optimum/formal/RP/SF165LP/Result.lean#L44) · [Verification](integer-optimum/verification.md) · [Statement map](integer-optimum/verification/theorems.md) · [Model](integer-optimum/model.md) · [Build](integer-optimum/formal/README.md) · [Contributions](integer-optimum/AI.md) · [History](integer-optimum/CHANGELOG.md) · [Diagram](#path-integer-optimum)

Given an undirected multigraph with nonnegative rational edge costs, connect every prescribed pair. Different pairs may share a tree and each edge is paid for once. This is the **minimum-cost requirement join** problem with unit requirements.

**Manuscript 2.4.** The [main theorem](integer-optimum/paper.pdf#page=4) now includes the existence of rational minimizers. A [worked example](integer-optimum/paper.pdf#page=5) explains the test for deleting several edges at once. The algorithm and guarantee are unchanged from [v2](https://github.com/LamKappa/research-results/blob/0cc504a7d45b89c26b3a8f46c750895274fa22e1/results/steiner-forests/integer-optimum/README.md).

**Which guarantee?** [Version 1](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/README.md) bounded the cost of a deterministic forest by **1.6563** times the integer optimum. The same forest satisfies this bound against every real feasible point of an explicit cost-dependent LP. The program outputs the forest and the sparse LP in polynomial bit time. If a demand cannot be connected, it reports infeasibility and the LP is infeasible.

**Which LP?** The LP keeps the original edge coordinates. All branches of a recursive call use the same vector of savings, though each may remove different edges. A binary edge vector lifts exactly when its edges serve all the demands. On feasible inputs, the [ordered bounds](integer-optimum/formal/RP/SF165LP/Result.lean#L25) are

$$
L_{\mathrm{cut}} \le \mathrm{LP} \le \mathrm{OPT} \le c(H) \le 1.6563 \mathrm{LP}.
$$

Here $\mathrm{LP}$ denotes the new minimum. The factor does not extend to the ordinary cut minimum $L_{\mathrm{cut}}$. [Lu and An](https://arxiv.org/abs/2612.40262v1) and [Alimi, Byrka and Łukasiewicz](https://arxiv.org/abs/2612.47077v1) study another relaxation, Forest-BCR.

The [scope note](integer-optimum/proof.md#scope-of-the-physical-comparison) clarifies the rate and distance conditions used in Proposition 21 and Lemma 22 of v1.

## Single-path sampling for prescribed pairs

**[A 1.67835-Approximation for Steiner Forest](approximation/README.md)** · v4 · Paper v4 · AI research candidate

**Single-path sampling.** On a feasible instance every seed returns a feasible forest. With a uniform seed, the expected cost is at most **1.67835** times the integer optimum. The earlier deterministic analysis uses a different cost-dependent LP. The two LPs have no established dominance relation. The 1.6563 analysis gives no new bound for this sampler. See [Theorem B](approximation/verification/theorems.md#thm-random) for the sampling argument and the [resource comparison](approximation/README.md#resource-bounds-in-v3) for the seed budget and recursion depth.

[Paper](approximation/paper.pdf) · [LaTeX](approximation/paper.tex) · [Model](approximation/model.md) · [Research path](#path-approximation) · [Contributions](approximation/AI.md) · [Lean entry](approximation/formal/README.md) · [Statement map](approximation/verification/theorems.md) · [Verification](approximation/verification.md) · [Versions](approximation/CHANGELOG.md)

## How large must an improving exchange be?

**[A Linear Lower Bound on Improving Exchanges in Steiner Forest](linear-exchanges/README.md)** · v2 · Paper v2 · AI research candidate

Start at a specified inclusion-minimal tree. On some instances its cost is almost twice optimum. Even if a move can buy part of each chosen star of an optimal forest, discard arbitrary old edges and regroup the demands, any improvement has to touch linearly many stars. The constant depends on the desired proximity to two.

The paper also treats metric links and shared physical paths. A separate construction has maximum degree three and disjoint demand endpoints. This is a lower bound on moves from a particular state. It leaves algorithms free to start elsewhere or use a different potential.

[Paper](linear-exchanges/paper.pdf) · [LaTeX](linear-exchanges/paper.tex) · [Research path](#path-linear-exchanges) · [Contributions](linear-exchanges/AI.md) · [Lean entry](linear-exchanges/formal/README.md) · [Theorems A–D](linear-exchanges/verification/theorems.md) · [Verification](linear-exchanges/verification.md) · [Versions](linear-exchanges/CHANGELOG.md)

## Component and facility budgets

**[Witness Exchanges for Steiner Forests with Component or Facility Budgets](paper/README.md)** · v5 · Paper v2 · AI research candidate

[PDF, v2](paper/paper.pdf) · [Hexagon 2612.03282v3](https://hexagonmath.org/2612.03282v3) · [Research path](#path-paper) · [LaTeX, v2](paper/paper.tex) · [Lean project](paper/formal/README.md) · [Statements](paper/formal/Steiner.lean) · [Verification](paper/verification.md)

The budget $k$ has two different meanings. In the first problem it specifies the number of terminal groups. In the second it limits the facilities one may open. Neither problem prescribes demand pairs.

| Problem | Guarantee | Standalone note |
| --- | --- | --- |
| [k-Sum-of-Steiner (minimum q-Steiner forest)](k-sum/README.md) | Exactly $k$ terminal components. Cost at most $(\ln 4+\varepsilon)$ times a computed LP lower bound. | v4 · AI research candidate · [Earlier Lean project](k-sum/formal/README.md) |
| [k-median Steiner forest](k-median/README.md) | At most $k$ open facilities. Total cost at most $(\ln 4+\varepsilon)C^\ast+F^\ast$ for the edge and opening costs of one optimum. | v3 · AI research candidate |

**Formal coverage added in release v2.** The [joint Lean project](paper/formal/README.md) supports the component algorithm and LP bound (K1, K2), the facility algorithm (F1) and the balanced exchange lemma (F2). The [time proofs](paper/formal/README.md#how-execution-enters-the-proof) use one polynomial degree across precisions for K1 and a polynomial for each fixed precision for F1. The standalone notes retain their earlier verification records.

In the component-count problem, [Ravi](https://doi.org/10.1016/0020-0190(94)00034-4) allows at most q trees. For q = k, a cheaper or equally priced forest with exactly k components can be obtained by splitting between terminals. [Vygen](https://www.or.uni-bonn.de/~vygen/files/tokyo.pdf#page=48) uses *minimum weight k-Steiner forest* in the component-count sense. The budget does not count connected demand pairs.

### Facility location with network design

Here the hard budget limits the **number of facilities**. [Lai and Xu](https://doi.org/10.1016/j.ejor.2015.10.003) minimize the connection cost without opening charges. The facility result in this collection includes opening costs. It does not impose a per-facility capacity. In [Airports and Railways](https://doi.org/10.4230/LIPIcs.STACS.2016.6), the budget parameter instead bounds the number of cities in a component.

When every terminal is both a client and an eligible site, there are no other sites or clients, and opening is free, the optima agree for $1\le k\le n$. Open one site in each tree in one direction. In the other, remove cycles and irrelevant components, then split between terminals until exactly k trees remain. [Full comparison](paper/README.md#how-the-budgets-relate).

Both the terminal set and $k$ are part of the input. The graph may have zero-cost edges. The algorithmic factors hold for every fixed positive $\varepsilon$. The $\ln 4$ statement is an upper bound on the gap of the specified partition LP. No tightness claim is made.

## AI research path

### Path approximation

**A 1.67835-Approximation for Steiner Forest**

[Research record and sources](approximation/research/route.md) · [Paper](approximation/paper.pdf) · [Verification](approximation/verification.md)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/research/steiner-forests/approximation/32566d3940e9c84a-dark.png">
  <img src="../../assets/research/steiner-forests/approximation/32566d3940e9c84a-light.png" alt="Research path for A 1.67835-Approximation for Steiner Forest">
</picture>

### Path integer-optimum

**A Cost-Dependent LP Bound for the 1.6563-Approximation to Steiner Forest**

[Research record and sources](integer-optimum/research/route.md) · [Paper](integer-optimum/paper.pdf) · [Verification](integer-optimum/verification.md)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/research/steiner-forests/integer-optimum/da1b21b24f51a25a-dark.png">
  <img src="../../assets/research/steiner-forests/integer-optimum/da1b21b24f51a25a-light.png" alt="Research path for A Cost-Dependent LP Bound for the 1.6563-Approximation to Steiner Forest">
</picture>

### Path linear-exchanges

**A Linear Lower Bound on Improving Exchanges in Steiner Forest**

[Research record and sources](linear-exchanges/research/route.md) · [Paper](linear-exchanges/paper.pdf) · [Verification](linear-exchanges/verification.md)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/research/steiner-forests/linear-exchanges/b1f1950b6402dc2d-dark.png">
  <img src="../../assets/research/steiner-forests/linear-exchanges/b1f1950b6402dc2d-light.png" alt="Research path for A Linear Lower Bound on Improving Exchanges in Steiner Forest">
</picture>

### Path paper

**Witness Exchanges for Steiner Forests with Component or Facility Budgets**

[Research record and sources](paper/research/route.md) · [Paper](paper/paper.pdf) · [Verification](paper/verification.md)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/research/steiner-forests/paper/e65a5b3d564ddfe1-dark.png">
  <img src="../../assets/research/steiner-forests/paper/e65a5b3d564ddfe1-light.png" alt="Research path for Witness Exchanges for Steiner Forests with Component or Facility Budgets">
</picture>

[All research paths](../../RESEARCH.md)
