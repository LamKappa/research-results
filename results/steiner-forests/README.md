# Steiner forests

The input specifies the number of groups. The algorithm chooses which terminals to connect, without prescribed pairs.

| Problem | Guarantee | Version and status |
| --- | --- | --- |
| [k-Sum-of-Steiner](k-sum/README.md) | Exactly $k$ terminal components. Cost at most $(\ln 4+\varepsilon)$ times a computed LP lower bound. | v1 · AI research candidate |

Both the terminal set and $k$ are part of the input. The graph may have zero-cost edges. The algorithmic factors hold for every fixed positive $\varepsilon$. The $\ln 4$ statement is an upper bound on the gap of the specified partition LP. No tightness claim is made.
