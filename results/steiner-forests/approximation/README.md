# A 1.6885-Approximation for Steiner Forest

**steiner-forests/approximation · v2 · AI research candidate · SF-RP-16885**

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean statement](formal/RP/Tempo/SyncFinal.lean#L71) · [Build](formal/README.md) · [Verification](verification.md) · [Research path](research/route.md)

## Result

Given a finite undirected multigraph with nonnegative rational edge costs and a list of required vertex pairs, buy a set of original edges connecting every pair. Count the cost of an edge once, however many paths use it. The input supplies no partition and no reference solution. This is the prescribed-pair Steiner Forest problem, also known as the minimum-cost requirement join in [Agrawal, Klein and Ravi](https://doi.org/10.1137/S0097539792236237).

Write $O$ for the minimum feasible cost, $L_0$ for the ordinary demand-cut optimum, and $L$ for the optimum of the cost-dependent LP constructed from the instance. The following three results concern the [same model](model.md).

| Claim | What is guaranteed | Scope |
| --- | --- | --- |
| [A. Deterministic algorithm and LP](verification/theorems.md#thm-forest) | On every feasible input the output forest $H$ satisfies $L_0 \le L \le O \le c(H) \le (3377/2000)L$. Every feasible edge set lifts with its original coordinates and both real minima have rational witnesses. | The LP is generated on both outcomes. Infeasibility is detected, and in this case the LP is infeasible. The improved upper bound uses the new LP. |
| [B. Sampling one path](verification/theorems.md#thm-random) | For every feasible input, each prescribed-length bit string gives a forest meeting every demand. The uniform mean is at most $(3377/2000)O$. The program also detects infeasibility. | The seed length depends only on the graph and demand list. On feasible zero-optimum inputs all strings and the deterministic algorithm give the same zero-cost forest. |
| [C. Computation](verification/theorems.md#thm-resources) | Fixed programs produce the outputs in polynomial time, including a joint run for the deterministic answer, LP and bit count. | The statement covers specified arithmetic and binary models. The fixed parameters are far beyond practical expansion. It includes writing the LP, with no need to optimize it. |

## What changed in v2

This edition expands the contribution statement in [v1](https://github.com/LamKappa/research-results/releases/tag/steiner-forests/approximation/v1) and expands the [research path](research/route.md). The algorithms, theorem statements, proofs, Lean inputs and numerical certificates are unchanged.

Chang Xu initiated the investigation and made the choice of which demands should share a tree a central question. He developed and revised early algorithms, tested counterexamples against the full set of available choices and identified how outside connections can change a local decision. His questions about pruning and replay helped motivate a joint analysis of grouping and connection costs. He also initiated and connected parallel studies of stronger relaxations and requested formalization.

AI systems, including OpenAI Codex, developed the final constructions, proofs, computational certificates and Lean formalization. Separate AI reviewers checked specified arguments and program interfaces. See [human and AI contributions](AI.md) for the division of work and the scope of review.

## Comparison and method

Two published same-model reference points are [Ahmadi et al., v1, Theorem 1](https://arxiv.org/pdf/2504.11398v1#page=4), with factor $2-10^{-11}$, and [Gupta and Traub, v1, Theorem 1.1](https://arxiv.org/pdf/2511.18460v1#page=2), with factor 1.994. The closest additional result identified in the 18 December 2026 comparison is Cheshm Jahan, Keshavarz Hedayati, Safari and Shahrezaei, [*Improved Steiner Forest Approximation via Cut Spaces*, Theorem 1.1](https://prove2.me/missions/Improved_Steiner_Forest_Approximation_via_Cut_Spaces), a publicly listed STOC 2027 submission. It gives a deterministic polynomial-time factor of about 1.94295 relative to integer optimum. The present 1.6885 bound applies to the same optimization problem. This numerical comparison makes no claim of exhaustive coverage, acceptance or priority.

The cut-space approach of Cheshm Jahan and coauthors also informed the deletion test. The [public account of Lemma 5.1](https://prove2.me/missions/Improved_Steiner_Forest_Approximation_via_Cut_Spaces) describes how to use purchased demand coordinates. Our [proof of Lemma 8](paper.pdf#page=14) gives the test used here. [Lemma 9](paper.pdf#page=15) adds the requirement that every retained subset can rely on its own short lists.

The key issue is buying a connection before knowing which pairs share an optimal tree. The procedure tests small lists of named demands. For any later selection of rows in one table, their own lists suffice to check which paths can be replaced. The stopping and purchasing estimates then use the very same groups of one comparison forest. A single vector of refunds has to fit every child of a decision. The [research path](research/route.md) distinguishes the mathematical construction from the checks that followed.

## Evidence and use

The [proof guide](proof.md) and [statement map](verification/theorems.md) link the three results and their supporting arguments to Lean. The [verification record](verification.md) separates the checks repeated for v2 from earlier builds and proof replays. No human proof review is claimed for the manuscript as a whole. See the [disclosure](AI.md) and [rights notice](LICENSE.md).

## Cite or report a problem

Cite *A 1.6885-Approximation for Steiner Forest*, AI research candidate, SF-RP-16885 v2, claims A–C, [GitHub release](https://github.com/LamKappa/research-results/releases/tag/steiner-forests/approximation/v2). The manuscript and the evidence are separately identified by the digests in the [statement map](verification/theorems.md). For corrections, [open an issue](https://github.com/LamKappa/research-results/issues) with the version, statement and first disputed step. Do not post restricted materials or private logs. No peer review or priority is claimed.

Build the single-file PDF with three runs of `pdflatex -no-shell-escape -halt-on-error paper.tex` in a clean directory. See [reproduction instructions](verification.md#reproduction) for the Lean project and exact certificate check.
