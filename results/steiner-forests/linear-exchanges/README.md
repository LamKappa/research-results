# A Linear Lower Bound on Improving Exchanges in Steiner Forest

**AI research candidate · steiner-forests/linear-exchanges/v2 · Manuscript version 2 · 1 January 2027**

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean statement](formal/RP/Exchange/Subcubic.lean#L72) · [Build](formal/README.md) · [Verification](verification.md) · [Research path](research/route.md)

This revision changes the exposition only. The [previous text](https://github.com/LamKappa/research-results/blob/86397b7315648b865cae4fc8b30c47a3849e8e0d/results/steiner-forests/linear-exchanges/paper.pdf) and the [verification record](verification.md) distinguish the manuscript and evidence versions.

In prescribed-pair **Steiner Forest**, a support must join every required pair. Each edge is paid for once. This is the minimum-cost requirement join of [Agrawal, Klein and Ravi](https://doi.org/10.1137/S0097539792236237) with one unit of connectivity for each requested pair. Our examples have positive integer costs and no bound on the number of demands.

For every $ε>0$, arbitrarily large examples have an inclusion-minimal feasible tree costing more than $(2-ε)$ times optimum. In any cheaper solution a linear number of distinct stars of a fixed optimum must supply edges. The fraction can depend on $ε$. The test permits buying just part of a star, deleting every dispensable old edge and changing the partition of requests.

## What is proved

| Statement | Where to start | Scope |
| --- | --- | --- |
| [A. Physical moves](verification/theorems.md#thm-physical) | [Graph and requests](formal/RP/Exchange/Shape.lean) and [physical theorem](formal/RP/Exchange/Physical.lean) | All additional requests on the leaves are allowed, even a single connected terminal class. Small feasible moves from the old tree to a cheaper support must first raise the cost above that of the tree. |
| [B. Metric links](verification/theorems.md#thm-metric) | [Paths](formal/RP/Exchange/Links.lean) and [sequences](formal/RP/Exchange/Sequences.lean) | One exchange can be valued by distances or by the cost of a physical union. The metric sequence statement uses additive distances. |
| [C. Trial objective](verification/theorems.md#thm-trial) | [Component charges](formal/RP/Exchange/Trial.lean) | A fixed uniform penalty, even without imposing request feasibility. |
| [D. Degree three](verification/theorems.md#thm-degree) | [Resolved graph](formal/RP/Exchange/SplitGraph.lean) and [joint statement](formal/RP/Exchange/Subcubic.lean) | A separate graph of maximum degree three with disjoint demand endpoints. Both one-step bounds hold. |

These are limits on conclusions drawn from local optimality at a specified starting tree. They impose no hardness assumption and give no lower bound on algorithms that can avoid this state. The construction is existential. No efficient generator is claimed.

## Relation to earlier work

[Groß et al.](https://doi.org/10.4230/LIPIcs.ITCS.2018.31) study local search with paths, edge sets and a component potential. [Traub and Zenklusen](https://arxiv.org/abs/2107.07403) use witnesses in non-oblivious local search. Here the single-step test allows a whole family of physical purchases and simultaneous deletions. Theorem C isolates a uniform instance of a trial objective related to [the earlier approximation manuscript, v2, Section 4](https://github.com/LamKappa/research-results/blob/77fa7772679fcedd2fc99e06db03e2ba60dafd66/results/steiner-forests/approximation/paper.pdf). The Lean project reuses only the [finite graph definitions and reachability lemmas](https://github.com/LamKappa/research-results/blob/77fa7772679fcedd2fc99e06db03e2ba60dafd66/results/steiner-forests/approximation/formal/Research/Graph.lean) from that formal development. The exchange proof is independent of the approximation guarantee.

## Reproduction and citation

The [TeX source](paper.tex) is self-contained. Use pdfLaTeX with Latin Modern and the packages listed in the preamble. Compile in a clean directory until the references are stable. The resulting paper has 12 pages.

```sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex
```

Use the [reproduction commands](verification.md#reproduction) for the formal project and the [statement index](verification/theorems.md) for the source locations. The [AI disclosure](AI.md) and [rights notice](LICENSE.md) describe attribution and terms. The manuscript is an AI research candidate. No human proof review is claimed.

Chang Xu maintains this release through the LamKappa account. See the [license terms](LICENSE.md) for CC BY 4.0 and Apache 2.0 coverage.

*A Linear Lower Bound on Improving Exchanges in Steiner Forest*. AI-generated research manuscript, version 2, 1 January 2027. [GitHub steiner-forests/linear-exchanges/v2](https://github.com/LamKappa/research-results/tree/steiner-forests/linear-exchanges/v2/results/steiner-forests/linear-exchanges). For corrections, identify the version and the theorem, formula or declaration in the repository issue tracker.

## Human review and AI use

**1 January 2027.** The human contributor has reviewed and understood the main construction behind the exchange lower bound. This statement does not imply an understanding of every detail of the argument.

AI tools helped develop the proof. The [verification record](verification.md) links the construction to its Lean statements.
