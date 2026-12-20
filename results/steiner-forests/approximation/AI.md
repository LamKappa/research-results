# Human and AI contributions

**AI research candidate · v2 · 20 December 2026**

Chang Xu initiated and directed the investigation of Steiner Forest with prescribed demand pairs. This account expands the [v1 disclosure](https://github.com/LamKappa/research-results/blob/73df9e93172ad698b7d79846b84486612c710e26/results/steiner-forests/approximation/AI.md). It describes contributions to the research. The manuscript retains its AI research candidate designation and byline.

## Mathematical direction and scrutiny

Xu framed the problem around a choice that the algorithm must make without knowing the optimum. Which demands should share a tree, and when does the saving justify the extra connection cost? He proposed and revised recursive splitting procedures and asked that the remaining connections be repriced after real edges had been bought. He also proposed exploring randomized choices among nearly equal routes whose opportunities for sharing could differ considerably.

Xu tested claimed counterexamples against the moves available at every stage. For example, he pointed out that an early splitting proposal allowed recursion on both sides of a cut. A counterexample that examined just one side did not apply. He also strengthened a family of examples by adding intermediate vertices and an alternative shared path. AI analysis of these variants showed why a connection that looked dispensable in isolation could matter after an outside purchase. This led the team to withdraw an early claim that a separate recursive purchase option could be dropped.

Xu pressed for a guarantee for one executable procedure on general instances. He asked how its alternatives could compensate for one another when compared with the same optimum. His questions about pruning and replaying moat growth for the original pairs helped motivate joint analysis of grouping errors and the cost of connecting each group. He initiated parallel work on strengthened relaxations, identified results to bring back into the main investigation and requested formalization in Lean.

## Construction, proof and implementation

AI systems, including OpenAI Codex, developed the recorded algorithms and proofs using earlier project work, materials selected by Xu and the literature. In an early experiment, AI systems proposed sampling demand pairs and computing a minimum-cost T-join for the resulting odd endpoints. The [final sampling algorithm](paper.pdf#page=55) selects individual orders from a finite ticket list.

Earlier work on active connections and contraction gains by Gupta and Traub informed the use of a growth history. The project also studied the cut-space approach of Cheshm Jahan, Keshavarz Hedayati, Safari and Shahrezaei. Its [public description of Lemma 5.1](https://prove2.me/missions/Improved_Steiner_Forest_Approximation_via_Cut_Spaces) identifies a deletion test based on purchased demand coordinates. Related rank tests occur in earlier project work as well. The manuscript proves its own version of the test and does not invoke either paper's approximation guarantee.

AI systems developed the final short lists for all retained subsets, the joint comparison of stopping and purchases, the common refund vector and the accounting for shared edges and transfers across time. They derived the six response tables and verified the numerical certificate. They constructed and analyzed the cost-dependent LP, the deterministic recursion and the single-path sampler. They also wrote the Lean development and checking scripts, proved the time bounds for the specified programs, and drafted the English paper and diagrams.

## Review and limits

AI reviewers who did not write the arguments they examined checked specific proofs and program interfaces. A separate AI review rebuilt the formal project without prior project objects, using the same machine, toolchain and compiled public dependencies. Shared systems can have common blind spots. The [verification record](verification.md) describes which checks apply to each version.

Xu's scrutiny covered particular mathematical arguments and proposed algorithms. No human proof review is claimed for the complete manuscript. No peer review, institutional endorsement or priority is claimed.
