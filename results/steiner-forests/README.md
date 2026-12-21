# Steiner forests

**[A 1.6885-Approximation for Steiner Forest](approximation/README.md)** · v2 · AI research candidate

**Prescribed pairs.** In the minimum-cost requirement join problem, every listed pair must be connected. The input does not say which pairs should share a tree. The deterministic 1.6885 guarantee uses a cost-dependent relaxation. The separate sampler gives the same factor in expectation against integer optimum.

[Paper](approximation/paper.pdf) · [LaTeX](approximation/paper.tex) · [Research path](#path-approximation) · [Contributions](approximation/AI.md) · [Lean entry](approximation/formal/README.md) · [Statement map](approximation/verification/theorems.md) · [Verification](approximation/verification.md)

Version 2 documents Chang Xu’s mathematical direction, candidate algorithms and scrutiny of counterexamples alongside the AI work on the final proof and formalization. The mathematical results are unchanged.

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

**A 1.6885-Approximation for Steiner Forest**

[Research record and sources](approximation/research/route.md) · [Paper](approximation/paper.pdf) · [Verification](approximation/verification.md)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/research/steiner-forests/approximation/7836863990ac5164-dark.png">
  <img src="../../assets/research/steiner-forests/approximation/7836863990ac5164-light.png" alt="Research path for A 1.6885-Approximation for Steiner Forest">
</picture>

### Path paper

**Witness Exchanges for Steiner Forests with Component or Facility Budgets**

[Research record and sources](paper/research/route.md) · [Paper](paper/paper.pdf) · [Verification](paper/verification.md)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/research/steiner-forests/paper/e65a5b3d564ddfe1-dark.png">
  <img src="../../assets/research/steiner-forests/paper/e65a5b3d564ddfe1-light.png" alt="Research path for Witness Exchanges for Steiner Forests with Component or Facility Budgets">
</picture>

[All research paths](../../RESEARCH.md)
