# Real 3SUM on the Additive Real RAM via Prescribed Matrix Entries

**Real RAM · AI research candidate · 3sum/real-ram/v1 · 14 December 2026.** This paper solves Real 3SUM, including the all-target version known as Real-All-Nums-3SUM, on a Real RAM with exact unit-cost real addition, subtraction and comparison. Every doubling is charged. A real register can accumulate a coefficient of polynomial bit length. Short words handle control, addresses and ordinary integer arithmetic. **The same bounds are not established for an $O(\log n)$-bit Word RAM or a model charging by coefficient length.**

[Paper](paper.pdf) · [Editable TeX](paper.tex) · [Proof coverage and checks](verification.md) · [Lean project](formal/README.md) · [Licenses](LICENSE.md)

## What the algorithms return

The three lists $A,B,C$ each have length at most $n$. Their entries can be arbitrary reals, including negative values, zeros and repetitions. Lists can be empty. Each original position $k$ in $C$ receives a flag and, when true, two original indices $i,j$ such that $A[i]+B[j]=C[k]$. A negative result certifies that no pair exists. Asking whether any flag is true solves the decision problem. Negating the third list gives the zero-sum convention of [Chan, Vassilevska Williams and Xu, Problems 2.1 and 2.2](https://arxiv.org/abs/2203.08356v2).

| Claim in version 1 | Guarantee on the additive Real RAM | Where to read |
| --- | --- | --- |
| R | Las Vegas, $n^{3/2}\exp(O(\sqrt{\log n}))$ expected time for each fixed input. Every bit stream gives correct termination. | Sections 3–7, 11–12 |
| D | Deterministic, $n^{5/3}\exp(O(\sqrt{\log n}))$ worst-case time on the same inputs and outputs. | Sections 3–6, 8–12 |
| S | Both Real RAM bounds for a single list. Each third index gets a zero-sum witness at three pairwise distinct original indices, or a negative answer. | Section 11.1 and both end-to-end proofs |
| P | Deterministic evaluation of prescribed entries of a short signed integer matrix product, with a positive real scale. Repeated records and repeated requests are allowed. | Section 3, equation (1) |

The cost includes building the tables, ordering the data, reading random bits, processing unsuccessful selections, recovering the original indices and writing the answers. The [seven Lean entry checks](formal/RealT4.lean) include the two per-position witness equivalences. The theory concerns algorithms in the stated model. The Lean project is a proof development and supplies no numerical performance benchmark.

## Method and related work

Progression-free row codes isolate requested coefficients. A descending pass shares the shifts across a batch. Biasing every coefficient allows signed digits to be recovered by exact order comparisons. Reduction modulo a small prime can change those comparisons. In the deterministic search a failed proximity query certifies a gap over the entire cell, so the next round still uses only one actual anchor per endpoint test.

The literature comparison was checked on 14 December 2026. For the Real RAM results, see [Alman and Vassilevska Williams, Theorem 35 and Lemma 36(b)](https://arxiv.org/abs/2610.06783v1) and [Chan, Itakura, Ma and Yu, Corollary 5.10](https://arxiv.org/abs/2610.42012v2). The latter limits comparisons of input reals to very short sums and differences. [Fischer, Polak and Schmidt, Section 1.1](https://arxiv.org/abs/2610.10153v1) explain the different cost rule of realistic comparison-addition. The paper makes no priority claim.

## Rebuilding and citing

The single TeX file includes all three original TikZ figures and its bibliography. Use pdfLaTeX with T1, English Babel, geometry, AMS math and theorem support, New PX text and math fonts, microtype, enumitem, booktabs, caption, fancyhdr, TikZ with arrows.meta, titlesec, hyperref and glyphtounicode. Work in an empty directory containing a copy of `paper.tex`. The following commands produced 18 pages with TeX Live 2026.

```sh
export SOURCE_DATE_EPOCH=1797206400 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3
do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error paper.tex || exit 1
done
```

For Lean 4.35.0, use the [locked build and replay instructions](formal/README.md). The [verification record](verification.md) identifies the exact checked bytes and separates the finite formal bounds from the Real RAM interpretation.

Cite *Real 3SUM on the Additive Real RAM via Prescribed Matrix Entries*, AI-generated research manuscript, version 1, 14 December 2026, `3sum/real-ram/v1`, followed by the relevant claim letter.

## Reporting a problem

For a non-sensitive correction, [open an issue](https://github.com/LamKappa/research-results/issues) with the version, claim and first disputed step. For a build issue, include tool versions and a minimal example. **Do not post details of sensitive problems publicly.** Use a private reporting channel and keep private logs, credentials, personal data and unpublished materials out of public reports.

OpenAI models working through Codex developed the proofs and prepared the manuscript. Separate AI reviewers examined the mathematics and its correspondence to Lean. No human proof review is claimed. LamKappa is the release maintainer only. The original manuscript, figures, TeX and documentation use CC BY 4.0. Original Lean code and configuration use Apache-2.0. See [Rights and reuse](LICENSE.md) for attribution and third-party exclusions.
