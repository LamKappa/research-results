# Human and AI contributions

**AI research candidate · v3 · 22 December 2026**

Chang Xu initiated and directed the investigation of Steiner Forest with prescribed demand pairs. The summary of the earlier work is adapted from the [v2 contribution statement](https://github.com/LamKappa/research-results/blob/77fa7772679fcedd2fc99e06db03e2ba60dafd66/results/steiner-forests/approximation/AI.md) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). It describes contributions to the research. The manuscript retains its AI research candidate designation and byline.

## Mathematical direction and scrutiny

Xu framed the problem around a choice that the algorithm must make without knowing the optimum. Which demands should share a tree, and when does the saving justify the extra connection cost? He proposed and revised recursive splitting procedures and asked that the remaining connections be repriced after real edges had been bought. He also proposed exploring randomized choices among nearly equal routes whose opportunities for sharing could differ considerably.

Xu tested claimed counterexamples against the moves available at every stage. For example, he pointed out that an early splitting proposal allowed recursion on both sides of a cut. A counterexample that examined just one side did not apply. He also strengthened a family of examples by adding intermediate vertices and an alternative shared path. AI analysis of these variants showed why a connection that looked dispensable in isolation could matter after an outside purchase. This led the team to withdraw an early claim that a separate recursive purchase option could be dropped.

Xu pressed for a guarantee for one executable procedure on general instances. He asked how its alternatives could compensate for one another when compared with the same optimum. His questions about pruning and replaying moat growth for the original pairs helped motivate joint analysis of grouping errors and the cost of connecting each group. He initiated parallel work on strengthened relaxations, identified results to bring back into the main investigation and requested formalization in Lean.

For this revision, Xu asked for a structural advance on general instances, pointed to new work on the Steiner tree problem, and requested a paper and Lean proofs for the improved result.

## Algorithms, proof and implementation

AI systems, including OpenAI Codex, drew on previous project work, the literature and material selected by Xu. Earlier experiments involved sampling demand pairs and finding a minimum-cost T-join. The [single-path algorithm here](verification/theorems.md#thm-random) draws one purchase or stops at each step. The masks of a purchase have physical witnesses. Serving a prescribed pair remains an explicit requirement.

The stopping argument draws on earlier work by Gupta and Traub on active components and gains from contraction. The cut-space approach of Cheshm Jahan, Keshavarz Hedayati, Safari and Shahrezaei informed the deletion test, as discussed in [the preceding manuscript](https://github.com/LamKappa/research-results/blob/77fa7772679fcedd2fc99e06db03e2ba60dafd66/results/steiner-forests/approximation/paper.pdf). See the [public account of Lemma 5.1](https://prove2.me/missions/Improved_Steiner_Forest_Approximation_via_Cut_Spaces). The team also examined [the Steiner tree algorithm of Li, Zeng, Zhang and Zhang](https://arxiv.org/abs/2612.27841v1) when investigating shared paths. The new bound relies on its own comparison on prescribed pairs.

AI systems developed the algorithms and proofs in this edition. In particular they devised the bounded-rank search, the simultaneous test for several earlier labels, the payments from double crossings, and the closure calculation used in the price response. They derived and checked the rational data, proved the cost and execution bounds, adapted the earlier proof libraries and wrote the new Lean files, verification software, manuscript and diagram.

## Review and responsibility

Separate AI readers reviewed specified proof arguments, computational data and program interfaces. They did not write the arguments they examined. The [verification record](verification.md) identifies the fixed versions, the scope of the reviews, the shared environment and the limitations of these checks. AI systems can have common blind spots.

Xu examined particular mathematical arguments and early algorithmic choices. No human proof review is claimed for the manuscript as a whole. This account records research contributions. It makes no claim of peer review, human authorship of the final proofs, institutional endorsement or priority.
