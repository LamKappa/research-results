# Integer min-plus convolution

Given two signed binary arrays, minimize the sum of their entries separately for every sum of indices. For each minimum the algorithm returns one pair of original indices and counts **all** minimizing pairs. Equal entries at different positions count separately.

| Paper | Model | Version |
| --- | --- | --- |
| [Integer Min-Plus Convolution with Unbounded Integer Registers](integer-registers/README.md) | Unit-cost exact addition, subtraction and comparison on auxiliary integer registers. No short-word Word RAM or arbitrary-real-input bound. | v5 · AI research candidate · [paper v1](https://github.com/LamKappa/research-results/releases/tag/min-plus-convolution/integer-registers/v1) |

The registers start from one. Every doubling costs an addition, even when the result grows far beyond a machine word. Ordinary data, addressing, control and output are charged by bit length.

## Two deterministic worst-case bounds

[AI research path](integer-registers/research/route.md)

Let $L$ be the total length of both arrays. Write $M$ for the largest supplied magnitude length, raised to at least one. Then $B=M+\mathrm{bits}(L)+6$, counting one bit for zero.

| Result | Time in this model | Evidence |
| --- | --- | --- |
| [Theorem A](integer-registers/paper.pdf#page=1) | $(L+1)^{3/2}\exp(O(\sqrt{\log(2+L)}))\mathrm{poly}(B)$ | [Lean A](integer-registers/formal/Evidence/TheoremA.lean#L81) gives the output and time bound for the charged controller with the integer version of the prescribed-entry program. |
| [Theorem B](integer-registers/paper.pdf#page=8) | $O((L+1)^{3/2}\mathrm{poly}(B))$ | [Lean B](integer-registers/formal/Evidence/TheoremB.lean#L16) gives the stronger bound using one prime per band. |

**What changed in v3.** The [paper](integer-registers/paper.pdf) ([Hexagon 2612.05420v1](https://hexagonmath.org/2612.05420v1)) describes the formal checks available at its first release. Both convolution theorems now have Lean proofs. In Theorem B, each local count is at most the block length. The Lean implementation uses a prime larger than that bound for every occupied band. This proves the full convolution result without formalizing the more general multiple-prime reconstruction in the appendix. See [the exact charges and verification limits](integer-registers/verification.md).

## Why count again?

For the arrays $(0,1)$ and $(-1,0)$ at index sum $1$, both $(0,1)$ and $(1,0)$ give value $0$. During refinement only one of those pairs was ahead at the previous precision. Keeping it suffices to recover a witness, but counting only its branch would miss the tie. [Pages 3–4](integer-registers/paper.pdf#page=3) give the example and the batched equality test.

## Related problems

In [Cygan et al., Section 1.2](https://arxiv.org/pdf/1702.07669v2#page=2), **MinConv** asks for the first $n$ values on two arrays of length $n$. Reversing both arrays gives the other end. This equivalence concerns the values. [Section 2](integer-registers/paper.pdf#page=2) compares the bit and real models and discusses [earlier work on the Min-Plus Convolution Hypothesis](https://arxiv.org/pdf/2610.06783v1#page=10). The register bounds here give no refutation in the conventional model.

Theorem A uses [Lemma P of the Real 3SUM paper](https://github.com/LamKappa/research-results/blob/c445d219781e87a60e66db52ad76e2c4ea5d7dfd/results/3sum/real-ram/paper.pdf#page=3) to compute prescribed entries of a sparse matrix product.

[Source](integer-registers/paper.tex) · [Lean build and replay](integer-registers/formal/README.md) · [Verification record](integer-registers/verification.md) · [Version history](integer-registers/CHANGELOG.md)

## AI research path

[Research record and sources](integer-registers/research/route.md) · [Paper](integer-registers/paper.pdf) · [Verification](integer-registers/verification.md)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/research/min-plus-convolution/integer-registers/1cbe30bf1460b224-dark.png">
  <img src="../../assets/research/min-plus-convolution/integer-registers/1cbe30bf1460b224-light.png" alt="Research path for Integer Min-Plus Convolution with Unbounded Integer Registers">
</picture>

[All research paths](../../RESEARCH.md)
