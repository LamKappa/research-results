# Balanced tree exchanges for k-median Steiner forest

**steiner-forests/k-median · v3 · note · AI research candidate**

[Proof](proof.md) · [Model](model.md) · [Verification](verification.md) · [Live status](https://github.com/LamKappa/research-results/blob/main/results/steiner-forests/README.md) · [History](CHANGELOG.md)

Choose at most $k$ facilities and buy edges so that each client can reach an open site. Minimize the total cost of edges and openings. Clients may share any purchased path. Each edge and each open site is paid for once.

**Web edition v3.** This update restores visible set braces in the [v2 proof](proof.md). The note has no standalone Lean project. The combined paper’s v2 project covers [F1](https://github.com/LamKappa/research-results/blob/bcbbf0ba87a9de36fa03da0c368ec012781b7157/results/steiner-forests/paper/formal/Steiner.lean#L151) and [F2](https://github.com/LamKappa/research-results/blob/bcbbf0ba87a9de36fa03da0c368ec012781b7157/results/steiner-forests/paper/formal/Steiner/Balance.lean#L1431).

**F1.** On finite undirected graphs with nonnegative rational edge and opening costs, for every fixed rational $0<\varepsilon\le1$ the proposed deterministic algorithm detects infeasibility or returns a network $F$ and open set $O$ satisfying

$$
 |O|\le k,\qquad c(F)+\phi(O)\le(\ln4+\varepsilon)C^\ast+F^\ast.
$$

Here $C^\ast$ and $F^\ast$ come from the same minimum-total-cost solution. The coefficient one on opening costs is part of this combined inequality. It does not bound the output's opening costs separately. The bit running time is polynomial for fixed precision. Its degree depends on $\varepsilon$, while $k$ is part of the input.

**F2.** [The balanced exchange lemma](proof.md#2-a-balanced-exchange-lemma) concerns two spanning trees on the same vertices with disjoint edge identities. They have equal numbers of red edges, all incident to a common root. Give the second tree a partition into connected blocks of at most $p$ edges with at most one red edge each. The blocks can be grouped, at most $p+1$ per group, and paired with a partition of the first tree's edges. Each individual replacement in the original first tree preserves the tree and its red count.

## How the budget is kept

A red edge at a virtual root names a site. [Section 4](proof.md#4-initialization-search-and-cost) initializes a tree with exactly the guessed number of red edges and maintains that number throughout the search. F2 permits the addition of whole pieces even when exchanging a single piece would change the count. Repeated site names are charged separately during the search and only once in the output.

F1 uses [Section 2 of *A partition certificate for k-Sum-of-Steiner*, v1](https://github.com/LamKappa/research-results/blob/steiner-forests/k-sum/v1/results/steiner-forests/k-sum/proof.md#2-small-trees-and-their-witnesses) for the tree decomposition and harmonic estimate. F2 is self-contained. Neither claim requires the companion note's partition LP or precision bound.

## Comparison and credit

For the model without opening charges, [Lai and Xu, *Improved algorithms for joint optimization of facility locations and network connections* (2016)](https://doi.org/10.1016/j.ejor.2015.10.003) give $2-1/|J|$ for a nonempty client set $J$ on the complete graph. Passing to shortest-path distances preserves the optimum on connected inputs. See also [Lai's thesis, Theorem 3.1](https://theses.lib.polyu.edu.hk/bitstream/200/8306/1/b28279608.pdf#page=75). With free openings, F1 gives a bound independent of the number of clients. The earlier bound can be smaller for few clients. F1 also allows nonnegative opening costs.

The harmonic search builds on [Traub and Zenklusen, Section 3](https://arxiv.org/abs/2107.07403). The grouping argument handles the common-root count constraint. The comparison was checked on 13 December 2026. No priority claim is made.

## Citation and reports

Cite [*Balanced tree exchanges for k-median Steiner forest* (2026), tag `steiner-forests/k-median/v2`](https://github.com/LamKappa/research-results/tree/steiner-forests/k-median/v2/results/steiner-forests/k-median), claim F1 or F2. The [exchange diagnostic](exchange.py) belongs to that version.

OpenAI Codex sessions developed the arguments, wrote the note and performed the checks. LamKappa maintains the release and claims no authorship. [AI disclosure](AI.md) · [Text and code licenses](LICENSE.md)

For public corrections, [open an issue](https://github.com/LamKappa/research-results/issues) with the tag, claim and first disputed step. Keep sensitive information out of public reports.

## Human review and AI use

**1 January 2027.** The human contributor’s review covered the main approach to connection and opening costs under a facility budget. The contributor understands this framework without claiming to understand every technical detail.

The argument was developed with AI assistance. See the [joint paper’s Lean coverage of F1 and F2](../paper/verification.md).
