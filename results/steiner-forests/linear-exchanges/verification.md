# Verification of A Linear Lower Bound on Improving Exchanges in Steiner Forest

**AI research candidate · steiner-forests/linear-exchanges/v2 · 1 January 2027**

The lower bound concerns the size of an improving exchange within the stated neighborhood. No human proof review is claimed.

[Paper, version 2 (12 pages)](paper.pdf) · [TeX](paper.tex) · [Previous edition](https://github.com/LamKappa/research-results/blob/86397b7315648b865cae4fc8b30c47a3849e8e0d/results/steiner-forests/linear-exchanges/README.md)

This revision changes the exposition only. The statements and arguments were compared with the preceding manuscript. The Lean sources, dependencies and computational evidence are unchanged. No new Lean build is claimed.

| Current file | SHA-256 |
| --- | --- |
| `paper.tex` | `e8809780281309ac8e95bb3858e4fa4af39565078bfff99ca03742593392bf7d` |
| `paper.pdf` | `2d8e827c3cd67b8e6cd142b960604acdf284afdeab205749fbc8177c937055d0` |

[Theorems A–D](verification/theorems.md) are now 1.1, 6.1, 7.1 and 8.1. The original Lemmas 1–7 correspond to 2.1, 3.1, 4.1, 4.2, 4.3, 5.1 and 8.2. The statement index retains the original identifiers and points to the revised text. Its checksums identify this edition.

## Earlier verification record

The checks, dates, hashes and manuscript locations below refer to [the preceding edition](https://github.com/LamKappa/research-results/blob/86397b7315648b865cae4fc8b30c47a3849e8e0d/results/steiner-forests/linear-exchanges/verification.md) or the earlier versions identified there. The new text retains the same mathematical claims.

**AI research candidate · 21 December 2026.** The [nine-page paper](https://github.com/LamKappa/research-results/blob/86397b7315648b865cae4fc8b30c47a3849e8e0d/results/steiner-forests/linear-exchanges/paper.pdf) contains four theorems and seven numbered lemmas. The [correspondence](verification/theorems.md) records 98 distinct supporting declarations. [Exchange.complete](formal/RP/Exchange/Subcubic.lean#L72) binds the four main conclusions. The separately indexed short-link lemmas include both thresholds in Theorem B. No human proof review is claimed.

| Check | Scope and result | Limits |
| --- | --- | --- |
| Source review | The originating AI checked the graph, the uniform permutation count, physical edge deletion, demand readback, added demands, costs, trial objective, metric paths and the matching construction. | An author check can share assumptions with the proof. |
| Additional review | An AI reviewer who did not implement this construction independently examined the four statements, seven lemmas and formal definitions. It found no unresolved mathematical objection. Captions in the overview and research diagram were tightened to keep the trajectory endpoint and the no-spoke condition explicit. | Same model family and host. The review covers the stated local tests, with no inference about how an algorithm would reach them. |
| Lean | The author build and independent clean project builds passed. The independent reviewer also rebuilt just the shipped sources and queried all 296 named lemmas and theorems. [Replay record](verification/replay.json) | Same public dependency cache. No independent rebuild of the compiler or mathlib. |
| Presentation | Source and PDF inspected. Three pdfLaTeX passes, nine A4 pages, embedded fonts, printed AI designation, both figures and all pages checked. The route was rendered in light and dark themes. | Rendering and file checks establish presentation and identity. |

## Scope by claim

| Claim | Main declarations | Boundary |
| --- | --- | --- |
| [A](verification/theorems.md#thm-physical) | `Exchange.physical_theorem`, `Exchange.Family.barrier` | Arbitrary positive accuracy, arbitrarily large graphs and every enlargement of the leaf requests. The proof is existential. |
| [B](verification/theorems.md#thm-metric) | `Exchange.Family.short_metric`, `Exchange.Family.short_physical`, `Exchange.Family.metric_barrier` | Abstract feasibility is required. Only the additive metric convention is used for the metric sequence. |
| [C](verification/theorems.md#thm-trial) | `Exchange.Family.trial_result` | A uniform trial value at a specified tree, independent of how that state might arise. |
| [D](verification/theorems.md#thm-degree) | `Exchange.Resolved.subcubic` | Matching of requests, maximum degree three and the one-step claims. There is no star-optimality requirement in the resolved graph. |

The formal proof uses the same parameter choices and integer costs. Lemma 6 uses an existential count of colors in Lean. The manuscript chooses final components and Lean can group some of them together. Both yield the two inequalities used by the proof. The explanatory remarks about references, potential functions and historical comparisons are outside the formal statements. No computational search or externally trusted numerical test enters the existence proof.

## Fixed files and trust

| File or input set | SHA-256 |
| --- | --- |
| [paper.tex](https://github.com/LamKappa/research-results/blob/86397b7315648b865cae4fc8b30c47a3849e8e0d/results/steiner-forests/linear-exchanges/paper.tex) | `f40ed0e3384dad1ccd6606e9ebe6480aa4ab4d99592024fdba41c6ea58405b46` |
| [paper.pdf](https://github.com/LamKappa/research-results/blob/86397b7315648b865cae4fc8b30c47a3849e8e0d/results/steiner-forests/linear-exchanges/paper.pdf) | `7d5ae903dfaded652546cb417ffae8f172f6cda3920f2233dcf15a80e15fc92c` |
| [Canonical Lean inputs](verification/inputs.json) | `a0beb84660c9a6a53b97a10a45cba1a4bcb6f9047f4fe5c3bd98cb29c8fa366d` |
| Root-relative sorted digest lines | `f7585b64807af05e656db8ee3703767565f643cd2165d8430f30ca5d05538ec0` |

The project uses Lean 4.35.0 on macOS arm64 and nine locked public packages. The reviewer compared package configurations, locked commits and 28,824 cached artifact digests with the [previous dependency record](https://github.com/LamKappa/research-results/blob/77fa7772679fcedd2fc99e06db03e2ba60dafd66/results/steiner-forests/approximation/verification/replay.json). This comparison did not involve a fresh checkout of those dependencies. The separate 33-module build began with zero compiled local modules. The build and direct queries took about 93 seconds on that host with provisioned dependencies.

The [per-declaration report](verification/axioms.json) has four entries using no axioms and 292 using subsets of `propext`, `Classical.choice` and `Quot.sound`. There is no unfinished proof axiom, additional axiom or native decision procedure in the checked results. The trusted base includes the Lean kernel and its installed environment. [Named locations](verification/declarations.json) and [claims](verification/claims.json) allow checking the exact statements.

## Reproduction

Use Python 3.10 or later in the directory containing this page. The first command checks the archive. The second additionally runs Lake, reads the live axiom output and compares it with the stored report. Provision the public dependencies as described in the [build notes](formal/README.md). Use a new project directory with no local object files for a cold project rebuild.

```sh
python3 -BI verification/verify.py
python3 -BI verification/verify.py --lean
```

Check the [digest inventory](SHA256.json) against the trusted copy before relying on the archive. The inventory omits itself. File matches alone cannot establish semantic agreement with the paper.
