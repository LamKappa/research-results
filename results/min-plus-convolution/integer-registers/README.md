# Integer Min-Plus Convolution with Unbounded Integer Registers

**AI research candidate · min-plus-convolution/integer-registers/v6 · Manuscript version 2 · 1 January 2027** We study integer min-plus convolution (MinConv) with unbounded integer registers. Only exact addition, subtraction and comparison of auxiliary integers have unit cost. Ordinary input, addressing, control and output are charged by bits. **Neither time bound is established here on a short-word Word RAM or for arbitrary real inputs.**

**Version 3 added Lean proofs of both theorem statements, including their time bounds in Model A.** The [version 1 paper](https://github.com/LamKappa/research-results/releases/tag/min-plus-convolution/integer-registers/v1) was unchanged in v3. Its description of proof coverage records what was available in version 1. Theorem B now has a proof using one prime per band for the convolution requests.

This revision changes the exposition only. The [previous text](https://github.com/LamKappa/research-results/blob/a74874c570bafd7225bb48c008e8c64653eee929/results/min-plus-convolution/integer-registers/paper.pdf) and the [verification record](verification.md) distinguish the manuscript and evidence versions.

[Paper](paper.pdf) · [Source](paper.tex) · [Theorem A](formal/Evidence/TheoremA.lean#L81) · [Theorem B](formal/Evidence/TheoremB.lean#L16) · [Build and replay](formal/README.md) · [Verification and limits](verification.md) · [Licenses](LICENSE.md)

[AI research path](research/route.md) · Version 5 records how we obtained two algorithms and revised their cost accounting during formalization. That release retained the [original v1 paper](https://github.com/LamKappa/research-results/releases/tag/min-plus-convolution/integer-registers/v1) and the [extended proofs at v3](https://github.com/LamKappa/research-results/releases/tag/min-plus-convolution/integer-registers/v3).

## Output and guarantees

For any two finite arrays of signed binary integers $A,D$ of total length $L$, report the following at every attainable index sum $k$, in order.

- The exact value $m_k = \min_{i+j=k}(A_i+D_j)$.
- One attaining pair of original zero-based indices. There is no least-index requirement.
- The exact number of attaining ordered index pairs, retaining repetitions at distinct positions.

An empty input array gives empty output. With $M$ the maximum supplied magnitude length, increased to at least one, use $B=M+\mathrm{bits}(L)+6$, where zero has one bit. Ordinary addresses have $O(B)$ bits. Auxiliary registers start with one. Each doubling is charged. No register bit access, multiplication, division, shift, remainder, floor or value-based addressing is available.

| Claim | Deterministic worst-case time in Model A | Evidence |
| --- | --- | --- |
| A, main result | $(L+1)^{3/2}\exp(O(\sqrt{\log(2+L)}))\mathrm{poly}(B)$ | Sections 1–7. Lean checks the charged controller, integer pointer program and explicit size-dependent bound. |
| B, stronger bound | $O((L+1)^{3/2}\mathrm{poly}(B))$ | Appendix A. Lean proves the same guarantee with a specialized lifted product and an explicit polynomial factor. |

The left indices are partitioned into equal blocks after padding. One current maximizing pair per block and index sum lets a batch of difference equalities identify an optimal pair for the next precision. A previous loser can tie, so the final pass recounts all matches at full precision. Theorem A uses only [Lemma P, Section 3, equation (1)](https://github.com/LamKappa/research-results/tree/c445d219781e87a60e66db52ad76e2c4ea5d7dfd/results/3sum/real-ram) of *Real 3SUM on the Additive Real RAM via Prescribed Matrix Entries*, version 1. Its use here is deterministic with scale one and integer data. Theorem A does not depend on B.

For B, one requested row fixes the left block. It can occur at most once per output index. In each occupied band the row capacity is therefore at least the block length. This lets one prime separate the rows and recover the counts exactly. The new proof covers the convolution theorem. It leaves the paper’s more general reconstruction by several primes outside the formal claim. [See the implementation differences and exact charges](verification.md).

## Comparisons checked on 16 December 2026

[Cygan et al., Section 1.2](https://arxiv.org/pdf/1702.07669v2#page=2) use MinConv for the first $n$ values of two arrays of length $n$. Restricting the result gives those values. Reversing both inputs and combining the two prefixes gives all values. Witnesses and tie counts are additional requirements. [Fischer, Jin and Xu, Section 1 and footnote 1](https://arxiv.org/pdf/2610.10354v1#page=3) specify the polynomial-weight Word RAM convention. [Alman and Vassilevska Williams, p. 10](https://arxiv.org/pdf/2610.06783v1#page=10) report a refutation of the conventional hypothesis. Neither claim here gives that refutation.

For arrays of length at most $n$ allowing positive infinity, [Chen, Mao and Zhang, Lemma 5.1](https://arxiv.org/pdf/2611.24386v1#page=31) give deterministic bit complexity $\widetilde O(n^{1.99985})\mathrm{poly}(B)$ for values and finite witnesses. [Zhou, Definition 3.4 and Lemmas 3.5–3.6](https://arxiv.org/pdf/2611.15792v1#page=11) gives the corresponding randomized exponent 1.9601397040925 with joint error at most $\eta$ and polynomial dependence on $B+\log(1/\eta)$.

[Liu, Theorem 1.1 and Appendix A](https://hexagonmath.org/2612.02029v1) reports deterministic $O(n^{1.8340})$ time for equal-length real arrays with unit-cost copying, addition and comparison, returning values and least minimizing first indices. The stated polynomial input mass implies $O(M+\log n)$ bits per real register on integer inputs, our interpretation of the invariant. This manuscript permits much larger coefficients. The cited statements do not promise the full tie counts. These are comparisons of stated guarantees. No priority or fastest-algorithm claim is made.

## Rebuild and cite

The [TeX source](paper.tex) is self-contained. Use pdfLaTeX with Latin Modern and the packages listed in the preamble. Compile in a clean directory until the references are stable. The resulting paper has 13 pages.

```sh
set -eu
export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error paper.tex
done
```

*Integer Min-Plus Convolution with Unbounded Integer Registers*. AI-generated research manuscript, version 2, 1 January 2027. [GitHub min-plus-convolution/integer-registers/v6](https://github.com/LamKappa/research-results/tree/min-plus-convolution/integer-registers/v6/results/min-plus-convolution/integer-registers). Cite `min-plus-convolution/integer-registers/v3` for the extended formal evidence. OpenAI models working through Codex developed the mathematics, proof code and manuscript. Separate AI reviewers checked the paper and the correspondence to Lean. No human proof review or peer review is claimed. LamKappa serves only as release maintainer. Original manuscript and documentation use CC BY 4.0. Original code and configuration use Apache-2.0. See the [rights map](LICENSE.md).

For public corrections, [open an issue](https://github.com/LamKappa/research-results/issues) identifying the version, claim and disputed step. Use a private maintainer channel for sensitive reports. Keep unpublished material and private logs out of public issues.

## Human review and AI use

**1 January 2027.** The human contributor has reviewed and understood the main algorithmic framework. Some technical proof details were developed using AI tools and verified in Lean. The contributor did not independently check those details line by line. [Scope of the Lean checks](verification.md).
