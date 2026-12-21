# All-Target Integer 3SUM on the Word RAM with Counts, Signed Sums and Witnesses

**3sum/word-ram/v1 · AI research candidate · 21 December 2026.** On a short-word **Word RAM**, this deterministic algorithm computes one answer at every target position in three integer lists. The same run takes $O(n^{1.8357})$ worst-case time and $O(n^{1.663})$ writable words, including the output. Its Boolean part is the three-set version of **All-Nums-3SUM**. The program uses bounded integer arithmetic and needs no Real RAM operations.

[Read the paper](paper.pdf) · [TeX](paper.tex) · [W1 in Lean](formal/Word3/Theorem.lean#L13) · [Build guide](formal/README.md) · [Verification](verification.md) · [Replay summary](formal/replay.json) · [Research path](research/route.md) · [Licenses](LICENSE.md)

## The joint guarantee

The three signed lists $A,B,C$ have lengths at most $n$. Fix integers $\kappa\ge 1$ and $h\ge 0$. The entry magnitudes are at most $n^\kappa$ and the two source weight magnitudes at most $(n+2)^h$. Empty lists, negative values, zeros and repetitions are allowed. The program, constants and coefficient of the $O(\log(n+2))$ word length are fixed before $n$ and the instance.

For every original position $k$ of $C$, the program writes four consecutive words.

| Field | Meaning |
| --- | --- |
| Count | Number of ordered pairs of original positions $(i,j)$ with $A_i+B_j=C_k$ |
| Signed sum | Sum of $f_i g_j$ over exactly those pairs |
| Two indices | One-based original positions of a matching pair when the count is positive, and two zeros otherwise |

Each occurrence of a repeated target receives its own row. A zero signed sum can coexist with many matches. The claim requires neither distinct values nor few solutions. It does not include listing all pairs, choosing a least witness or enforcing three distinct positions in a single list.

[Theorem W1](paper.pdf#page=1) is the sole main claim. [The machine](formal/Word3/Machine.lean#L86), [the finite bounds](formal/Word3/AllTargets.lean#L20) and [the interpretation of each output](formal/Word3/OriginalRows.lean#L18) identify its formal scope. The bounds are asymptotic. The constant tables and size cutoff are enormous. The package proves existence of a finite instruction tree for each fixed input class. It contains no extracted practical solver.

## Why the output matters

With distinct values and negated targets, the flags are the [All-Nums-3SUM of Chan, Vassilevska Williams and Xu, Problem 2.2](https://arxiv.org/pdf/2203.08356v2#page=14). Permuting roles gives the older [All-Integers-3SUM reporting form, Section 8](https://par.nsf.gov/servlets/purl/10086590#page=34) of the [JACM article](https://doi.org/10.1145/3186893). On distinct values the count is the [#All-Nums-3SUM](https://arxiv.org/pdf/2303.14572v1#page=15) count. For lists, distinct source values carry both multiplicities and sums of signed weights.

Our method bounds the number of **distinct digit residuals** in a retained cell. A unit-weight test can then recover both output sums, even with cancellation. We test the lengths of correction lists while choosing rows and reuse padded tensor buffers across tail frequencies. The [technical record](research/route.md) distinguishes inherited ideas, changes and verification.

## Comparison with prior work

We checked the following source versions on **20 December 2026 UTC**. The comparison concerns the stated interfaces. It makes no claim of priority, optimality or a time record.

- [Chan, Itakura, Ma and Yu, Corollary 2.4](https://arxiv.org/pdf/2610.42012v2#page=9) give randomized all-target membership. [Carmel, Theorem 1.1 and Section 5](https://arxiv.org/pdf/2612.10907v1) gives an integer decision bound and obtains per-target successes in the proof. [shreshth-s, Corollary 65](https://github.com/shreshth-s/thin-matrix-results/blob/537b461857b1529710f30446dfa278e6887f1d92/outputs/exponent-improvement.tex#L5105-L5122) explicitly gives deterministic per-target counts for sets.
- [Liu, Theorem 1.1](https://hexagonmath.org/pdf/2612.02029v1#page=1) gives deterministic $O(n^{1.8340})$ time for global 3SUM search over reals. The [polynomial register-mass invariant in Appendix A](https://hexagonmath.org/pdf/2612.02029v1#page=13) permits a short-word integer simulation with this same time exponent. The internal capped listing and recovery lemmas and [Liu's false-pass method](https://hexagonmath.org/pdf/2612.01673v1#page=5) are also relevant to all-target adaptations. The headline output alone establishes no time separation. We ascribe no simultaneous workspace bound of the present form to those papers.
- [He](https://github.com/HtBest/3sum-bound/blob/1fb7e2da07506d887db997e453af2853ae2c047e/Submission.lean#L26), [Spinoti](https://github.com/LSpinoti/3sum-bound/blob/ed5aa45c3e3636a1e04d7ddba72863fae1351e86/Submission.lean#L31) and [Østergaard](https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/c345a5166cf39ccabab6dec28f836e85bc44b93d/Submission.lean#L32) give Word RAM exponents near $1.81899$ for a [one-list decision benchmark](https://github.com/anthropics/formal-math/blob/e1a4e6508154ea59f030480661590a9fe3018011/3sum-apsp/EndStatement.lean#L53-L92). He's construction computes counts internally. The benchmark asks for one Boolean verdict.
- The proof uses ideas from [Wang's deterministic row-selection framework](https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/paper/weighted-caching-3sum.pdf), both Liu papers, and [Zhou's spectral geometry, v3](https://arxiv.org/abs/2611.38525v3). See Sections 1, 5–8, Appendix A and the [code credits](licenses/NOTICE.txt) for the precise uses. The earlier [Real RAM manuscript](https://github.com/LamKappa/research-results/tree/c445d219781e87a60e66db52ad76e2c4ea5d7dfd/results/3sum/real-ram) motivated the prescribed-entry question. Its long-register subroutine is outside the short-word model.

## Building and citing

The paper uses pdfLaTeX, TeX Live 2026 with New PX and TikZ. The diagram is drawn in [paper.tex](paper.tex). In a clean directory containing only that file, run the following command three times to produce 29 pages.

```sh
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -file-line-error paper.tex
```

The [Lean replay](formal/README.md) is independent of TeX. Cite by title, version 1, 21 December 2026, and tag `3sum/word-ram/v1`. OpenAI models working through Codex developed the arguments, wrote the manuscript and Lean code, and performed checks. No human proof review is claimed. LamKappa maintains the release and is not listed as a mathematical author. [Original documents and figures use CC BY 4.0, and original proof code and configuration use Apache-2.0](LICENSE.md), subject to the listed exceptions.

[Report an error](https://github.com/LamKappa/research-results/issues) with the tag, statement and affected step. For a sensitive issue, do not post private information or sensitive details publicly.
