# Integer Min-Plus Convolution with Unbounded Integer Registers

**AI research candidate · min-plus-convolution/integer-registers/v2 · 16 December 2026.** We study integer min-plus convolution (MinConv) with unbounded integer registers. Only exact addition, subtraction and comparison of auxiliary integers have unit cost. Ordinary input, addressing, control and output are charged by bits. **Neither time bound is established here on a short-word Word RAM or for arbitrary real inputs.**

GitHub v2 corrects the display of formulas. Cite [v1](https://github.com/LamKappa/research-results/releases/tag/min-plus-convolution/integer-registers/v1) for the paper and Lean proofs.

[Paper](paper.pdf) · [Source](paper.tex) · [Lean endpoint](formal/MinPlus/Machine.lean) · [Build and replay](formal/README.md) · [Verification and limits](verification.md) · [Licenses](LICENSE.md)

## Output and guarantees

For any two finite arrays of signed binary integers $A,D$ of total length $L$, report the following at every attainable index sum $k$, in order.

- The exact value $m_k = \min_{i+j=k}(A_i+D_j)$.
- One attaining pair of original zero-based indices. There is no least-index requirement.
- The exact number of attaining ordered index pairs, retaining repetitions at distinct positions.

An empty input array gives empty output. With $M$ the maximum supplied magnitude length, increased to at least one, use $B=M+\mathrm{bits}(L)+6$, where zero has one bit. Ordinary addresses have $O(B)$ bits. Auxiliary registers start with one. Each doubling is charged. No register bit access, multiplication, division, shift, remainder, floor or value-based addressing is available.

| Claim | Deterministic worst-case time in Model A | Evidence |
| --- | --- | --- |
| A, main result | $(L+1)^{3/2}\exp(O(\sqrt{\log(2+L)}))\mathrm{poly}(B)$ | Sections 1–7, Lean for the binary program and finite charges. The implementation of array passes and short operations by bit steps is a paper argument. |
| B, paper strengthening | $O((L+1)^{3/2}\mathrm{poly}(B))$ | Appendix A replaces the product routine by two lifted transforms. Paper proof only. |

The left indices are partitioned into equal blocks after padding. One current maximizing pair per block and index sum lets a batch of difference equalities identify an optimal pair for the next precision. A previous loser can tie, so the final pass recounts all matches at full precision. Theorem A uses only [Lemma P, Section 3, equation (1)](https://github.com/LamKappa/research-results/tree/c445d219781e87a60e66db52ad76e2c4ea5d7dfd/results/3sum/real-ram) of *Real 3SUM on the Additive Real RAM via Prescribed Matrix Entries*, version 1. Its use here is deterministic with scale one and integer data. Theorem A does not depend on B.

## Comparisons checked on 16 December 2026

[Cygan et al., Section 1.2](https://arxiv.org/pdf/1702.07669v2#page=2) use MinConv for the first $n$ values of two length-$n$ arrays. Restricting the result gives those values. Reversing both inputs and combining the two prefixes gives all values. Witnesses and tie counts are additional requirements. [Fischer, Jin and Xu, Section 1 and footnote 1](https://arxiv.org/pdf/2610.10354v1#page=3) specify the polynomial-weight Word RAM convention. [Alman and Vassilevska Williams, p. 10](https://arxiv.org/pdf/2610.06783v1#page=10) report a refutation of the conventional hypothesis. Neither claim here gives that refutation.

For arrays of length at most $n$ allowing positive infinity, [Chen, Mao and Zhang, Lemma 5.1](https://arxiv.org/pdf/2611.24386v1#page=31) give deterministic bit complexity $\widetilde O(n^{1.99985})\mathrm{poly}(B)$ for values and finite witnesses. [Zhou, Definition 3.4 and Lemmas 3.5–3.6](https://arxiv.org/pdf/2611.15792v1#page=11) gives the corresponding randomized exponent 1.9601397040925 with joint error at most $\eta$ and polynomial dependence on $B+\log(1/\eta)$.

[Liu, Theorem 1.1 and Appendix A](https://hexagonmath.org/2612.02029v1) reports deterministic $O(n^{1.8340})$ time for equal-length real arrays with unit-cost copying, addition and comparison, returning values and least minimizing first indices. The stated polynomial input mass implies $O(M+\log n)$ bits per real register on integer inputs, our interpretation of the invariant. This manuscript permits much larger coefficients. The cited statements do not promise the full tie counts. These are comparisons of stated guarantees. No priority or fastest-algorithm claim is made.

## Rebuild and cite

Compile the single self-contained source three times in a fresh directory with pdfLaTeX, New PX, TikZ, microtype, fancyhdr, titlesec, hyperref and the other packages in the preamble. TeX Live 2026 produced 11 A4 pages.

```sh
set -eu
export SOURCE_DATE_EPOCH=1797379200 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error paper.tex
done
```

Cite *Integer Min-Plus Convolution with Unbounded Integer Registers*, AI-generated research manuscript, version 1, 16 December 2026, `min-plus-convolution/integer-registers/v1`, with the relevant theorem letter. OpenAI models working through Codex developed the mathematics, proof code and manuscript. Separate AI reviewers checked the paper and the correspondence to Lean. No human proof review or peer review is claimed. LamKappa serves only as release maintainer. Original manuscript and documentation use CC BY 4.0. Original code and configuration use Apache-2.0. See the [rights map](LICENSE.md).

For public corrections, [open an issue](https://github.com/LamKappa/research-results/issues) identifying the version, claim and disputed step. Use a private maintainer channel for sensitive reports. Keep unpublished material and private logs out of public issues.
