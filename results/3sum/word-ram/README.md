# Deterministic All-Target Integer 3SUM on the Word RAM via Rectangular Tensor Rank

**AI research candidate · 3sum/word-ram/v3 · Manuscript version 3 · 1 January 2027** On the Word RAM with logarithmic words, this deterministic integer 3SUM algorithm needs no Real RAM operations. It computes a count, a signed weight sum and a witness or a negative answer at **every original target position**. The same run takes $O(n^{1.8158})$ worst-case time and $O(n^{1.62883})$ writable words including the output. The distinct-position version on one list has the same bounds.

[Paper](paper.pdf) · [TeX](paper.tex) · [Main Lean statements](formal/BOne/WordRAM.lean#L20-L24) · [Build guide](formal/README.md) · [Verification](verification.md) · [Replay summary](formal/replay.json) · [Research path](research/route.md) · [Licenses](LICENSE.md)

This revision changes the exposition only. The [previous text](https://github.com/LamKappa/research-results/blob/5f05ced9375a76e1c85ab4616e3196493d2f8fc5/results/3sum/word-ram/paper.pdf) and the [verification record](verification.md) distinguish the manuscript and evidence versions.

## What the program writes

**Theorem B1.** For three integer lists $A,B,C$, the row for position $k$ of $C$ concerns the ordered pairs $(i,j)$ with $A_i+B_j=C_k$. The first word counts these pairs and the second sums $f_i g_j$ over them. When the count is positive, the last two words give one such pair of original one-based positions. Otherwise both are zero. A zero weight sum alone says nothing about existence.

**Theorem B2.** For one integer list $X$, the row for each position $k$ counts ordered partners $(i,j)$ with $X_i+X_j+X_k=0$ and $i,j,k$ pairwise distinct. It has the same four fields. The two source roles may have different weights. The single-list program receives only the size, length and padded arrays for $X,f,g$.

Each length is at most $n$. For fixed integers $\kappa\ge 1$ and $\lambda\ge 0$, key magnitudes are at most $n^\kappa$ and the two signed **integer** weight magnitudes are at most $(n+2)^\lambda$. Repetitions, empty lists, zeros and negative values are allowed. Each problem has a fixed finite program chosen before the input size. The charged [machine](formal/Word3/Machine.lean#L18-L100) uses bounded integer arithmetic including multiplication, quotient and remainder, comparisons, memory accesses and control flow. The [expanded guarantees](formal/BOne/Concrete.lean#L17-L46) include loading, initialization and reading the answers. The proof is asymptotic, with very large constants. The package contains no extracted practical solver or list of all solutions.

## Relation to other 3SUM results

With sets and a sign change on the targets, the Boolean part is **Int-All-Nums-3SUM**, the integer version of [All-Nums-3SUM, Problems 2.1–2.2](https://arxiv.org/pdf/2203.08356v2#page=14). The same reporting task with the first role distinguished is called [All-Integers-3SUM](https://par.nsf.gov/servlets/purl/10086590#page=34). Counts on sets give the integer instance of [#All-Nums-3SUM](https://arxiv.org/pdf/2303.14572v1#page=15). Repeated keys in lists contribute with their original position multiplicities.

Our [previous integer Word RAM article, W1](https://github.com/LamKappa/research-results/tree/5de31f8b0dc3a2e689ed0e41ffabee319def5695/results/3sum/word-ram), gives the same three-list interface in deterministic $O(n^{1.8357})$ time and $O(n^{1.663})$ writable words. Both exponents decrease in B1. [Hexagon 2612.05326v1](https://hexagonmath.org/2612.05326v1) is the historical W1 article only. The [earlier additive Real RAM result](https://github.com/LamKappa/research-results/blob/c445d219781e87a60e66db52ad76e2c4ea5d7dfd/results/3sum/real-ram/paper.pdf#page=3) motivated the question about prescribed entries. Its large-register packing is outside this machine model.

The following comparisons concern the named versions, checked on 31 December 2026 UTC. No priority or optimality is claimed.

- [Yilin Liu, Theorem 1.1](https://hexagonmath.org/pdf/2612.02029v1#page=1) gives deterministic $O(n^{1.8340})$ real-input decision and one global witness. For polynomial integers the [Appendix A mass bound](https://hexagonmath.org/pdf/2612.02029v1#page=13) implies short-word simulation with the same exponent. It bounds physical registers before cancellation. The intermediate listing procedures serve many targets under restrictions on the solution volume.
- [Gajulapalli and James Liu, Theorem 4](https://hexagonmath.org/pdf/2612.08197v1#page=7) give deterministic $O(n^{1.920280})$ time for balanced integer supplied-target sums. They allow polylogarithmic weight bit lengths and charge for multiword work. Their indexing and search results have separate costs.
- The [public decision benchmark](https://github.com/anthropics/formal-math/blob/e1a4e6508154ea59f030480661590a9fe3018011/3sum-apsp/EndStatement.lean#L15-L92), including the [Bebel](https://github.com/josephbebel/3sum-egret-transfer/blob/dbba2b556222d784632faf652b020c89a65c78e5/Submission.lean) and [Sam Williams](https://github.com/samcamwilliams/3-xor-sum-bounds/blob/cca62f6dad6c77502d4f3133cf2e851b0c2b927c/Submission.lean) entries, uses its own bit-vector instruction set. Its final output requirement is a single verdict. Weighted internal operations already occur in these developments. This release makes no claim of benchmark acceptance.

## How the bounds fit together

We retain the projection, residual tests and output interpretation of v1. For the central product we use [a rectangular rank estimate](https://hexagonmath.org/pdf/2612.05793v1#page=4) and extend a layout using [Tao He’s seven-position masks](https://github.com/HtBest/3sum-bound/blob/1fb7e2da07506d887db997e453af2853ae2c047e/README.md#L23-L84). We control the costs of forming and removing extra terms before constructing the correction lists. Fixing part of the rank index leaves room for tail decoding and the output. The [research path](research/route.md) traces the changes and the [combined Lean result](formal/BOne/Verification.lean#L17) states the checked scope.

## Building and citing the paper

The [TeX source](paper.tex) is self-contained. Use pdfLaTeX with Latin Modern and the packages listed in the preamble. Compile in a clean directory until the references are stable. The resulting paper has 26 pages.

```sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -file-line-error paper.tex
```

*Deterministic All-Target Integer 3SUM on the Word RAM via Rectangular Tensor Rank*. AI-generated research manuscript, version 3, 1 January 2027. [GitHub 3sum/word-ram/v3](https://github.com/LamKappa/research-results/tree/3sum/word-ram/v3/results/3sum/word-ram). OpenAI models working through Codex developed the arguments, wrote the paper and Lean sources, and performed verification. No human proof review is claimed. Chang Xu (LamKappa) maintains the release. [Original documents and data use CC BY 4.0, original code and configuration Apache-2.0](LICENSE.md), with third-party exceptions and notices.

[Report errors](https://github.com/LamKappa/research-results/issues) with the version, statement and first disputed step. Please keep private data and sensitive details out of public reports.

## Human review and AI use

**1 January 2027.** The human contributor reviewed the design of the all-target Word RAM algorithms and understands their main ideas. No claim is made that this understanding extends to every technical detail.

The [verification record](verification.md) describes the Lean checks on the AI-developed arguments.
