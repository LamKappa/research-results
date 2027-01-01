# 3SUM

Choose the model by the input representation. Both papers answer every target position. The integer program also counts matching pairs and sums signed weight products.

## Integer 3SUM on the Word RAM

**[Deterministic All-Target Integer 3SUM on the Word RAM via Rectangular Tensor Rank](word-ram/README.md)** · v3 · Paper v3 · AI research candidate

**Short-word Word RAM.** For every target position in three integer lists, one deterministic run returns the number of matching index pairs, the sum of their signed weight products and a witness when a match exists. The keys and weights are polynomially bounded integers. The program uses no Real RAM operations.

The worst-case bounds are $O(n^{1.8158})$ time and $O(n^{1.62883})$ writable words, including output. A separate program handles the single-list version with three distinct indices under the same bounds.

[Paper (PDF)](word-ram/paper.pdf) · [Earlier text · Hexagon 2612.05326v2](https://hexagonmath.org/2612.05326v2) · [LaTeX](word-ram/paper.tex) · [Lean theorem](word-ram/formal/BOne/WordRAM.lean#L20) · [Verification](word-ram/verification.md) · [Build](word-ram/formal/README.md) · [History](word-ram/CHANGELOG.md) · [Diagram](#path-word-ram)

The word length is $O(\log(n+2))$ with a fixed constant for the input bounds. Repeated values keep their positions. A zero weight sum can accompany a positive count. The second program excludes a target's own index and repeated source indices.

### Comparing the output

[Liu, Theorem 1.1](https://hexagonmath.org/pdf/2612.02029v1#page=1) decides whether any solution exists and returns one witnessing triple in the positive case. [Appendix A](https://hexagonmath.org/pdf/2612.02029v1#page=13) discusses simulation on polynomially bounded integers. [Tao He’s construction](https://github.com/HtBest/3sum-bound/tree/1fb7e2da07506d887db997e453af2853ae2c047e) develops an integer Word RAM algorithm using translations and a seven-position encoding. Here each original target has its own output row.

For sets, after negating targets, the flags give [All-Nums-3SUM](https://arxiv.org/pdf/2203.08356v2#page=14) and the counts give [#All-Nums-3SUM](https://arxiv.org/pdf/2303.14572v1#page=15). Permuting roles gives the [All-Integers-3SUM reporting convention](https://par.nsf.gov/servlets/purl/10086590#page=34). For lists, equal values at different positions contribute separately.

### Earlier paper

[W1 and its proof](https://github.com/LamKappa/research-results/blob/5de31f8b0dc3a2e689ed0e41ffabee319def5695/results/3sum/word-ram/README.md) · [Earlier W1 paper on Hexagon](https://hexagonmath.org/2612.05326v1). This archive describes the first paper. It does not contain the results introduced in v2.

## Real 3SUM on the additive Real RAM

**Scope.** The bounds below count exact real additions, subtractions and comparisons at unit cost. Control and addresses use short words. Each doubling costs a step, yet a single real register can hold a multiple whose coefficient has polynomial bit length. The analysis gives no corresponding bound on an $O(\log n)$-bit Word RAM or when operations are charged by coefficient length.

| Paper | Output | Status |
| --- | --- | --- |
| [Real 3SUM on the Additive Real RAM via Prescribed Matrix Entries](real-ram/README.md) | One answer per original target position, with a witness for every positive answer | v4 · Paper v2 · AI research candidate |

**Evidence v2.** The [Lean theorems for R, D and S](real-ram/formal/RealT4/Paper.lean) now include the Real RAM time bounds. The [randomized statement](real-ram/formal/RealT4/PaperTime.lean#L107) charges each coin read and proves the expected time separately for every fixed input. [Lemma P](real-ram/formal/RealT4/PrescribedRam.lean#L39) gives the time, space and word length for computing the requested product entries. Cite [v1](https://github.com/LamKappa/research-results/releases/tag/3sum/real-ram/v1) for the original text. The revised manuscript keeps the same mathematical statements.

## Decision and witnesses

Given real lists $A,B,C$ of length at most $n$ each, decide for each $k$ whether $A[i]+B[j]=C[k]$ for some $i,j$. Repeated values keep their original positions. Negating the third list converts the sum to zero. The resulting flags answer the all-target problem *Real-All-Nums-3SUM* of [Chan, Vassilevska Williams and Xu, Problems 2.1–2.2](https://arxiv.org/abs/2203.08356v2). Here every positive answer also gives original witness indices. Ordinary decision asks whether any answer is positive. In the single-list version the three positions must be pairwise distinct.

## Time on this Real RAM

| Algorithm | Real RAM time for all targets, including witness recovery |
| --- | --- |
| Las Vegas | $n^{3/2}\exp(O(\sqrt{\log n}))$ in expectation for each fixed input. Every bit stream gives a correct terminating run. |
| Deterministic | $n^{5/3}\exp(O(\sqrt{\log n}))$ in the worst case. |

[Paper](real-ram/paper.pdf) · [Earlier text · Hexagon 2612.02188v1](https://hexagonmath.org/2612.02188v1) · [Lean build](real-ram/formal/README.md) · [Verification and limits](real-ram/verification.md) · [Version history](real-ram/CHANGELOG.md) · [Research path](#path-real-ram)

Section 2 compares the real operations used by [Alman and Vassilevska Williams, Theorem 35](https://arxiv.org/abs/2610.06783v1) with the more restrictive comparisons used by [Chan, Itakura, Ma and Yu, Corollary 5.10](https://arxiv.org/abs/2610.42012v2). The comparison was checked on 14 December 2026.

## AI research path

### Path real-ram

**Real 3SUM on the Additive Real RAM via Prescribed Matrix Entries**

[Research record and sources](real-ram/research/route.md) · [Paper](real-ram/paper.pdf) · [Verification](real-ram/verification.md)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/research/3sum/real-ram/6629d0df27d3f844-dark.png">
  <img src="../../assets/research/3sum/real-ram/6629d0df27d3f844-light.png" alt="Research path for Real 3SUM on the Additive Real RAM via Prescribed Matrix Entries">
</picture>

### Path word-ram

**Deterministic All-Target Integer 3SUM on the Word RAM via Rectangular Tensor Rank**

[Research record and sources](word-ram/research/route.md) · [Paper](word-ram/paper.pdf) · [Verification](word-ram/verification.md)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/research/3sum/word-ram/425da6d81fe634f6-dark.png">
  <img src="../../assets/research/3sum/word-ram/425da6d81fe634f6-light.png" alt="Research path for Deterministic All-Target Integer 3SUM on the Word RAM via Rectangular Tensor Rank">
</picture>

[All research paths](../../RESEARCH.md)
