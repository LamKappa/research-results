# Steiner forests

## Prescribed pairs and the integer optimum

**[A Deterministic 1.6563-Approximation for Steiner Forest](integer-optimum/README.md)** · v1 · AI research candidate

[Paper (PDF)](integer-optimum/paper.pdf) · [LaTeX](integer-optimum/paper.tex) · [Lean theorem](integer-optimum/formal/Candidate.lean#L15) · [Verification](integer-optimum/verification.md) · [Model](integer-optimum/model.md) · [Build](integer-optimum/formal/README.md) · [Contributions](integer-optimum/AI.md) · [History](integer-optimum/CHANGELOG.md) · [Diagram](#path-integer-optimum)

**Prescribed pairs, measured against an optimal forest.** On a finite undirected multigraph with nonnegative rational costs, a deterministic algorithm connects every required pair and pays once for each edge it uses. The cost is at most **1.6563** times the integer optimum. The algorithm detects infeasibility and runs in polynomial bit time.

The algorithm determines which demands share a component. Its input contains the graph and demand list alone. Parallel edges keep their identifiers, repeated demands remain separate and a feasible zero-cost instance yields a zero-cost forest. The output is acyclic.

The 1.67835 paper below retains a bound against a cost-dependent LP and a sampling guarantee. The **1.6563** factor applies to the deterministic output relative to the integer optimum.

## Cost-dependent LP and sampling for prescribed pairs

**[A 1.67835-Approximation for Steiner Forest](approximation/README.md)** · v3 · AI research candidate

Connect every prescribed pair and pay once per selected edge. No partition of the demands is given. For this minimum-cost requirement join problem, the deterministic algorithm returns a forest of cost at most **1.67835** times the optimum of the LP it generates. Its rows depend on the input costs. The sampler is feasible for every seed, with the same factor in expectation against the integer optimum.

The algorithm now tests several demand labels together and uses a single refund vector for all later subsets of purchases. [Version 2](https://github.com/LamKappa/research-results/releases/tag/steiner-forests/approximation/v2) used a different LP, fewer random bits in its upper bound and a smaller fixed recursion depth. The [resource comparison](approximation/README.md#resource-bounds-in-v3) records both sets of parameters. No dominance relation between the two LPs is claimed.

[Paper](approximation/paper.pdf) · [LaTeX](approximation/paper.tex) · [Model](approximation/model.md) · [Research path](#path-approximation) · [Contributions](approximation/AI.md) · [Lean entry](approximation/formal/README.md) · [Statement map](approximation/verification/theorems.md) · [Verification](approximation/verification.md) · [Versions](approximation/CHANGELOG.md)

## How large must an improving exchange be?

**[A Linear Lower Bound on Improving Exchanges in Steiner Forest](linear-exchanges/README.md)** · v1 · AI research candidate

Start at a specified inclusion-minimal tree. On some instances its cost is almost twice optimum. Even if a move can buy part of each chosen star of an optimal forest, discard arbitrary old edges and regroup the demands, any improvement has to touch linearly many stars. The constant depends on the desired proximity to two.

The paper also treats metric links and shared physical paths. A separate construction has maximum degree three and disjoint demand endpoints. This is a lower bound on moves from a particular state. It leaves algorithms free to start elsewhere or use a different potential.

[Paper](linear-exchanges/paper.pdf) · [LaTeX](linear-exchanges/paper.tex) · [Research path](#path-linear-exchanges) · [Contributions](linear-exchanges/AI.md) · [Lean entry](linear-exchanges/formal/README.md) · [Theorems A–D](linear-exchanges/verification/theorems.md) · [Verification](linear-exchanges/verification.md) · [Versions](linear-exchanges/CHANGELOG.md)

## Component and facility budgets

**[Witness Exchanges for Steiner Forests with Component or Facility Budgets](paper/README.md)** · v4 · AI research candidate

[PDF, v1](paper/paper.pdf) · [Hexagon 2612.03282v1](https://hexagonmath.org/2612.03282v1) · [Research path](#path-paper) · [LaTeX, v1](paper/paper.tex) · [Lean project](paper/formal/README.md) · [Statements](paper/formal/Steiner.lean) · [Verification](paper/verification.md)

The budget $k$ has two different meanings. In the first problem it specifies the number of terminal groups. In the second it limits the facilities one may open. Neither problem prescribes demand pairs.

| Problem | Guarantee | Standalone note |
| --- | --- | --- |
| [k-Sum-of-Steiner (minimum q-Steiner forest)](k-sum/README.md) | Exactly $k$ terminal components. Cost at most $(\ln 4+\varepsilon)$ times a computed LP lower bound. | v4 · AI research candidate · [Earlier Lean project](k-sum/formal/README.md) |
| [k-median Steiner forest](k-median/README.md) | At most $k$ open facilities. Total cost at most $(\ln 4+\varepsilon)C^\ast+F^\ast$ for the edge and opening costs of one optimum. | v3 · AI research candidate |

**Formal coverage in paper v2.** The [joint Lean project](paper/formal/README.md) supports the component algorithm and LP bound (K1, K2), the facility algorithm (F1) and the balanced exchange lemma (F2). The [time proofs](paper/formal/README.md#how-execution-enters-the-proof) use one polynomial degree across precisions for K1 and a polynomial for each fixed precision for F1. The standalone notes retain their earlier verification records.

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

**A Deterministic 1.6563-Approximation for Steiner Forest**

[Research record and sources](integer-optimum/research/route.md) · [Paper](integer-optimum/paper.pdf) · [Verification](integer-optimum/verification.md)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/research/steiner-forests/integer-optimum/128612cf59d5c4e9-dark.png">
  <img src="../../assets/research/steiner-forests/integer-optimum/128612cf59d5c4e9-light.png" alt="Research path for A Deterministic 1.6563-Approximation for Steiner Forest">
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
