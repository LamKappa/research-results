# Steiner forests

**[Witness Exchanges for Steiner Forests with Component or Facility Budgets](paper/README.md)** · v1 · AI research candidate

[PDF](paper/paper.pdf) · [Source](paper/paper.tex) · [Verification](paper/verification.md)

The budget $k$ has two different meanings. In the first problem it specifies the number of terminal groups. In the second it limits the facilities one may open. Neither problem prescribes demand pairs.

| Problem | Guarantee | Version and status |
| --- | --- | --- |
| [k-Sum-of-Steiner (minimum q-Steiner forest)](k-sum/README.md) | Exactly $k$ terminal components. Cost at most $(\ln 4+\varepsilon)$ times a computed LP lower bound. | v3 · AI research candidate · [Lean](k-sum/formal/README.md) |
| [k-median Steiner forest](k-median/README.md) | At most $k$ open facilities. Total cost at most $(\ln 4+\varepsilon)C^\ast+F^\ast$ for the edge and opening costs of one optimum. | v2 · AI research candidate |

**Formal coverage.** [K1 and K2 in Lean 4](k-sum/formal/KSum.lean) cover the physical forest and rational dual output for a variant of the algorithm, and the LP gap bound. [Replay instructions](k-sum/formal/README.md) and the [verification record](k-sum/verification.md) specify the exact scope. The standard bit-time bound and F1/F2 are outside this formalization.

In the component-count problem, [Ravi](https://doi.org/10.1016/0020-0190(94)00034-4) allows at most q trees. For q = k, a cheaper or equally priced forest with exactly k components can be obtained by splitting between terminals. [Vygen](https://www.or.uni-bonn.de/~vygen/files/tokyo.pdf#page=48) uses *minimum weight k-Steiner forest* in the component-count sense. The budget does not count connected demand pairs.

### Facility location with network design

Here the hard budget limits the **number of facilities**. [Lai and Xu](https://doi.org/10.1016/j.ejor.2015.10.003) minimize the connection cost without opening charges. The facility result in this collection includes opening costs. It does not impose a per-facility capacity. In [Airports and Railways](https://doi.org/10.4230/LIPIcs.STACS.2016.6), the budget parameter instead bounds the number of cities in a component.

When every terminal is both a client and an eligible site, there are no other sites or clients, and opening is free, the optima agree for $1\le k\le n$. Open one site in each tree in one direction. In the other, remove cycles and irrelevant components, then split between terminals until exactly k trees remain. [Full comparison](paper/README.md#how-the-models-relate).

Both the terminal set and $k$ are part of the input. The graph may have zero-cost edges. The algorithmic factors hold for every fixed positive $\varepsilon$. The $\ln 4$ statement is an upper bound on the gap of the specified partition LP. No tightness claim is made.
