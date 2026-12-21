# 3SUM

Choose the model by the input representation. Both papers answer every target position. The integer program also counts matching pairs and sums signed weight products.

## Integer 3SUM on the Word RAM

**[All-Target Integer 3SUM on the Word RAM with Counts, Signed Sums and Witnesses](word-ram/README.md)** · v1 · AI research candidate

A short-word **Word RAM** program processes three integer lists. For each original target it gives the number of matching index pairs, the sum of their signed weight products and a pair of original indices or two zeros if there is no match. A positive count survives even when the weights cancel. The separate Real RAM result below uses a different arithmetic model.

For fixed integer exponents $\kappa\ge 1$ and $h\ge 0$, each list has length at most $n$, entries have magnitude at most $n^\kappa$ and source weights have magnitude at most $(n+2)^h$. One deterministic execution takes $O(n^{1.8357})$ worst-case time and $O(n^{1.663})$ writable words, including the output. The word length is $O(\log(n+2))$ bits. The constants are large.

[Paper](word-ram/paper.pdf) · [Hexagon 2612.05326v1](https://hexagonmath.org/2612.05326v1) · [LaTeX](word-ram/paper.tex) · [W1 in Lean](word-ram/formal/Word3/Theorem.lean#L13) · [Build](word-ram/formal/README.md) · [Verification](word-ram/verification.md) · [Version history](word-ram/CHANGELOG.md) · [Research path](#path-word-ram)

### One witness and all targets

[Liu, Theorem 1.1](https://hexagonmath.org/pdf/2612.02029v1#page=1) decides whether the instance has any solution and returns one witnessing triple if it does. The deterministic $O(n^{1.8340})$ bound also applies to polynomially bounded integers by the register-mass argument in [Appendix A](https://hexagonmath.org/pdf/2612.02029v1#page=13). W1 reports a row for **each target** and bounds the workspace of that same run. The [full comparison](word-ram/README.md#comparison-with-prior-work) covers Liu's listing techniques, other all-target work and faster decision bounds.

For sets, after negating targets, the flags give [All-Nums-3SUM](https://arxiv.org/pdf/2203.08356v2#page=14) and the counts give [#All-Nums-3SUM](https://arxiv.org/pdf/2303.14572v1#page=15). Permuting roles gives the [All-Integers-3SUM reporting convention](https://par.nsf.gov/servlets/purl/10086590#page=34). For lists, equal values at different positions contribute separately.

## Real 3SUM on the additive Real RAM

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

[Paper](real-ram/paper.pdf) · [Hexagon 2612.02188v1](https://hexagonmath.org/2612.02188v1) · [Lean build](real-ram/formal/README.md) · [Verification and limits](real-ram/verification.md) · [Version history](real-ram/CHANGELOG.md) · [Research path](#path-real-ram)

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

**All-Target Integer 3SUM on the Word RAM with Counts, Signed Sums and Witnesses**

[Research record and sources](word-ram/research/route.md) · [Paper](word-ram/paper.pdf) · [Verification](word-ram/verification.md)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/research/3sum/word-ram/1c1856e15d765cdb-dark.png">
  <img src="../../assets/research/3sum/word-ram/1c1856e15d765cdb-light.png" alt="Research path for All-Target Integer 3SUM on the Word RAM with Counts, Signed Sums and Witnesses">
</picture>

[All research paths](../../RESEARCH.md)
