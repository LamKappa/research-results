# Real 3SUM on the Additive Real RAM via Prescribed Matrix Entries

**AI research candidate · 3sum/real-ram/v4 · Manuscript version 2 · 1 January 2027** This paper solves Real 3SUM, including the all-target version known as Real-All-Nums-3SUM, on a Real RAM with exact unit-cost real addition, subtraction and comparison. Every doubling is charged. A real register can accumulate a coefficient of polynomial bit length. Short words handle control, addresses and ordinary integer arithmetic. **The same bounds are not established for an $O(\log n)$-bit Word RAM or a model charging by coefficient length.**

[Paper](paper.pdf) · [TeX](paper.tex) · [R, D and S in Lean](formal/RealT4/Paper.lean) · [Lemma P](formal/RealT4/PrescribedRam.lean#L39) · [Build guide](formal/README.md) · [Verification](verification.md) · [Licenses](LICENSE.md)

This revision changes the exposition only. The [previous text](https://github.com/LamKappa/research-results/blob/c66f3616acb3aebff8930f192f22c5b9d4ff4cda/results/3sum/real-ram/paper.pdf) and the [verification record](verification.md) distinguish the manuscript and evidence versions.

**Research path in v3.** The [diagram and sources](research/route.md) trace the two searches and their verification. That documentation update preserved the v1 paper and all [v2 Lean evidence](https://github.com/LamKappa/research-results/tree/f0e8eca6fedb8988753d719473562d1bb40fc1ea/results/3sum/real-ram).

**What changed in v2.** The [v1 manuscript](https://github.com/LamKappa/research-results/tree/c445d219781e87a60e66db52ad76e2c4ea5d7dfd/results/3sum/real-ram) and [Hexagon 2612.02188v1](https://hexagonmath.org/2612.02188v1) record the original text. The v2 release left both paper files unchanged. The Lean proofs added in v2 connect the running programs to charged RAM steps, derive the uniform prefix law from independent fair bits and prove the final time inequalities. Page 18 of manuscript version 1 describes the evidence available at that time. See the [v2 time statements](formal/RealT4/PaperTime.lean#L94) for the extension.

## What the algorithms return

The three lists $A,B,C$ each have length at most $n$. Their entries can be arbitrary reals, including negative values, zeros and repetitions. Lists can be empty. Each original position $k$ in $C$ receives a flag and, when true, two original indices $i,j$ such that $A[i]+B[j]=C[k]$. A negative result certifies that no pair exists. Asking whether any flag is true solves the decision problem. Negating the third list gives the zero-sum convention of [Chan, Vassilevska Williams and Xu, Problems 2.1 and 2.2](https://arxiv.org/abs/2203.08356v2).

| Claim | Guarantee on the additive Real RAM | Where to read |
| --- | --- | --- |
| R | Las Vegas, $n^{3/2}\exp(O(\sqrt{\log n}))$ expected time for each fixed input. Every bit stream gives correct termination. | Sections 3–7, 11–12 |
| D | Deterministic, $n^{5/3}\exp(O(\sqrt{\log n}))$ worst-case time on the same inputs and outputs. | Sections 3–6, 8–12 |
| S | Both Real RAM bounds for a single list. Each third index gets a zero-sum witness at three pairwise distinct original indices, or a negative answer. | Section 11.1 and both end-to-end proofs |
| P | Deterministic evaluation of prescribed entries of a short signed integer matrix product, with a positive real scale. Repeated records and repeated requests are allowed. | Section 3, equation (3.1) |

The cost includes building the tables, ordering the data, reading random bits, processing unsuccessful selections, recovering the original indices and writing the answers. The [Lean entry file](formal/RealT4.lean) checks the four v2 formal statements of the paper claims alongside the seven original statements, including the two per-position witness equivalences. A negative answer is exactly `(false,0,0)`. The theory concerns algorithms in the stated model. The Lean project is a proof development and supplies no numerical performance benchmark.

## Method and related work

Progression-free row codes isolate requested coefficients. A descending pass shares the shifts across a batch. Biasing every coefficient allows signed digits to be recovered by exact order comparisons. Reduction modulo a small prime can change those comparisons. In the deterministic search a failed proximity query certifies a gap over the entire cell, so the next round still uses only one actual anchor per endpoint test.

The v1 manuscript records a literature comparison dated 14 December 2026. The v2 evidence update retained its scope. For the Real RAM results, see [Alman and Vassilevska Williams, Theorem 35 and Lemma 36(b)](https://arxiv.org/abs/2610.06783v1) and [Chan, Itakura, Ma and Yu, Corollary 5.10](https://arxiv.org/abs/2610.42012v2). The latter limits comparisons of input reals to very short sums and differences. [Fischer, Polak and Schmidt, Section 1.1](https://arxiv.org/abs/2610.10153v1) explain the different cost rule of realistic comparison-addition. The paper makes no priority claim.

## Rebuilding and citing

The [TeX source](paper.tex) is self-contained. Use pdfLaTeX with Latin Modern and the packages listed in the preamble. Compile in a clean directory until the references are stable. The resulting paper has 20 pages.

```sh
export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error paper.tex || exit 1
done
```

For Lean 4.35.0, use the [locked build and replay instructions](formal/README.md). The [verification record](verification.md) identifies the checked bytes, model, proof paths and limits of the checks.

*Real 3SUM on the Additive Real RAM via Prescribed Matrix Entries*. AI-generated research manuscript, version 2, 1 January 2027. [GitHub 3sum/real-ram/v4](https://github.com/LamKappa/research-results/tree/3sum/real-ram/v4/results/3sum/real-ram). For the expanded Lean evidence, also cite `3sum/real-ram/v2` and the declaration name.

## Reporting a problem

For a non-sensitive correction, [open an issue](https://github.com/LamKappa/research-results/issues) with the version, claim and first disputed step. For a build issue, include tool versions and a minimal example. **Do not post details of sensitive problems publicly.** Use a private reporting channel and keep private logs, credentials, personal data and unpublished materials out of public reports.

OpenAI models working through Codex developed the proofs and prepared the manuscript. A separate nonauthor AI reviewer checked the v2 statements against the paper and independently reran the Lean checks on the same machine. No human proof review is claimed. LamKappa is the release maintainer only. The original manuscript, figures, TeX and documentation use CC BY 4.0. Original Lean code and configuration use Apache-2.0. See [Rights and reuse](LICENSE.md) for attribution and third-party exclusions.

## Human review and AI use

**1 January 2027.** The human contributor has reviewed and understood the main algorithmic framework. Some technical proof details were developed using AI tools and verified in Lean. The contributor did not independently check those details line by line. [Scope of the Lean checks](verification.md).
