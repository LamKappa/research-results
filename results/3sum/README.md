# Real 3SUM on the additive Real RAM

**Scope.** The bounds below count exact real additions, subtractions and comparisons at unit cost. Control and addresses use short words. Each doubling costs a step, yet a single real register can hold a multiple whose coefficient has polynomial bit length. The analysis gives no corresponding bound on an $O(\log n)$-bit Word RAM or when operations are charged by coefficient length.

| Paper | Output | Status |
| --- | --- | --- |
| [Real 3SUM on the Additive Real RAM via Prescribed Matrix Entries](real-ram/README.md) | One answer per original target position, with a witness for every positive answer | Web v3 · Lean evidence v2 · AI research candidate |

**Evidence v2.** The [Lean theorems for R, D and S](real-ram/formal/RealT4/Paper.lean) now include the Real RAM time bounds. The [randomized statement](real-ram/formal/RealT4/PaperTime.lean#L107) charges each coin read and proves the expected time separately for every fixed input. [Lemma P](real-ram/formal/RealT4/PrescribedRam.lean#L39) gives the time, space and word length for computing the requested product entries. Cite [v1](https://github.com/LamKappa/research-results/releases/tag/3sum/real-ram/v1) for the unchanged paper.

## Decision and witnesses

Given real lists $A,B,C$ of length at most $n$ each, decide for each $k$ whether $A[i]+B[j]=C[k]$ for some $i,j$. Repeated values keep their original positions. Negating the third list converts the sum to zero. The resulting flags answer the all-target problem *Real-All-Nums-3SUM* of [Chan, Vassilevska Williams and Xu, Problems 2.1–2.2](https://arxiv.org/abs/2203.08356v2). Here every positive answer also gives original witness indices. Ordinary decision asks whether any answer is positive. In the single-list version the three positions must be pairwise distinct.

## Time on this Real RAM

| Algorithm | Real RAM time for all targets, including witness recovery |
| --- | --- |
| Las Vegas | $n^{3/2}\exp(O(\sqrt{\log n}))$ in expectation for each fixed input. Every bit stream gives a correct terminating run. |
| Deterministic | $n^{5/3}\exp(O(\sqrt{\log n}))$ in the worst case. |

[Paper](real-ram/paper.pdf) · [Hexagon 2612.02188v1](https://hexagonmath.org/2612.02188v1) · [Lean build](real-ram/formal/README.md) · [Verification and limits](real-ram/verification.md) · [Version history](real-ram/CHANGELOG.md)

Section 2 compares the real operations used by [Alman and Vassilevska Williams, Theorem 35](https://arxiv.org/abs/2610.06783v1) with the more restrictive comparisons used by [Chan, Itakura, Ma and Yu, Corollary 5.10](https://arxiv.org/abs/2610.42012v2). The comparison was checked on 14 December 2026.

## AI research path

[Research record and sources](real-ram/research/route.md) · [Paper](real-ram/paper.pdf) · [Verification](real-ram/verification.md)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/research/3sum/real-ram/6629d0df27d3f844-dark.png">
  <img src="../../assets/research/3sum/real-ram/6629d0df27d3f844-light.png" alt="Research path for Real 3SUM on the Additive Real RAM via Prescribed Matrix Entries">
</picture>

[All research paths](../../RESEARCH.md)
