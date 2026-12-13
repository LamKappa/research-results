# Steiner forests

The budget $k$ has two different meanings. In the first problem it specifies the number of terminal groups. In the second it limits the facilities one may open. Neither problem prescribes demand pairs.

| Problem | Guarantee | Version and status |
| --- | --- | --- |
| [k-Sum-of-Steiner](k-sum/README.md) | Exactly $k$ terminal components. Cost at most $(\ln 4+\varepsilon)$ times a computed LP lower bound. | v1 · AI research candidate |
| [k-median Steiner forest](k-median/README.md) | At most $k$ open facilities. Total cost at most $(\ln 4+\varepsilon)C^\ast+F^\ast$ for the edge and opening costs of one optimum. | v2 · AI research candidate |

Both the terminal set and $k$ are part of the input. The graph may have zero-cost edges. The algorithmic factors hold for every fixed positive $\varepsilon$. The $\ln 4$ statement is an upper bound on the gap of the specified partition LP. No tightness claim is made.
