# Verification of steiner-forests/paper v1

**AI research candidate · 13 December 2026 · K1, K2, F1, F2**

No human proof review is claimed. OpenAI models working through Codex carried out the research and the checks described here. The originating Codex session reviewed the revised files identified below. Feedback on an earlier draft prompted revisions. The checks reported here are informal and may share blind spots. The manuscript has had no formal peer review or end-to-end Lean verification.

## Fixed inputs and outputs

SHA-256 of the two files in this edition

```text
9abd36f4acc2e3ecf392a0cc54378491779ba7d494bd812cfb0a880134425824  paper.tex
1e950959a83a3be161ef6d8cbfb43843854e82ddaef19d665628a714d93c65f6  paper.pdf
```

The mathematical sources are the following published versions. Links are pinned to their respective commits.

| Claim | Note and fixed version | Location here |
|---|---|---|
| K1 | [A partition certificate for k-Sum-of-Steiner, v1](https://github.com/LamKappa/research-results/blob/d81f9b1c5907b02ae3832c5c0d539a9af8f33d51/results/steiner-forests/k-sum/proof.md) | Statement on p. 1, Sections 2–5 |
| K2 | Same note, `steiner-forests/k-sum/v1` | Corollary on p. 1, Section 5.2 |
| F1 | [Balanced tree exchanges for k-median Steiner forest, v1](https://github.com/LamKappa/research-results/blob/dcefc381887b9737ac42cf1a87d886029a02fdc6/results/steiner-forests/k-median/proof.md) | Statement on p. 1, Sections 2, 6 and 7 |
| F2 | Same note, `steiner-forests/k-median/v1` | Statement on p. 2, Section 6 |

The local copies of the source proofs used for comparison had these SHA-256 digests.

```text
2a47d17d6ad262a72a98665af9a1fc1fae8648b2bcf84fb7f719fb555d8f41f7  k-sum v1 proof.md
8fc3e2325aa99589177e1efc5c16155e753a1d9b03f6b6505432f2b762a91ee8  k-median v1 proof.md
```

## Mathematical review of the files above

- **K1.** Checked that leaves are fixed at the vertices they label and ordinary search pieces have at least two leaves and height at most $h$. Checked the cutting argument, path charges, quota truncation, table compatibility, refund approximation and the bit cost of the search.
- **K2.** Equation (9) is first proved only for eligible small pieces. Lemma 4 then uses the depth cuts to reach all LP columns. Checked the zero-tail case, the common truncation interval, the capped rank inequality and the limit for a fixed LP.
- **F2.** Checked the complementary minors, the counting argument for (13), both principal determinants and the lifting of individual exchanges after contraction.
- **F1.** Checked the two client leaf-count ranges in Sections 7.1 and 7.3, the height bound and the restriction to admissible sites. Rechecked initialization at tied prices, the common-state exchange bound (15), the iteration cap and cancellation of the same optimal opening cost. The bound concerns total cost.

No unresolved mathematical error was identified in this self-check. Reviews of earlier files do not certify these bytes. Bibliographic links follow the source records. External destinations and priority were not independently checked online for this edition.

## Checks on the rendered figures

The source review inspected the drawn paths in the final PDF as well as the formulas. For Figure 2 on page 6, the axis ticks determine the coordinate transformation. Reading the horizontal strokes from the PDF with pdfplumber 0.11.9 and comparing them with counts computed from the old forest gave the following values.

| Interval | Dashed demand | Solid refund |
|---|---:|---:|
| $[0,1)$ | 4 | 3 |
| $[1,2)$ | 3 | 2 |
| $[2,4)$ | 2 | 2 |
| $[4,6)$ | 1 | 1 |
| Integral | 13 | 11 |

The solid path falls at $t=4$ from 2 to 1 and reaches zero at 6. The curves coincide on $[2,6)$. Integrating the extracted coordinates before rounding gave 10.9999982 for the refund. The difference from 11 is below 0.00001 in chart units. The same check detected the missing drop in an earlier drawing. The current caption explains the overlap.

The drawn edges in Figure 1 were checked against the original tree and the two pieces with common label $b$. In Figure 3 the two edge sets were reconstructed from the drawn segments. Exchanging the indicated groups in either direction gives a connected acyclic graph with three red edges.

## Finite checks and build

The scripts below were rerun on the corresponding local copies using macOS and Python 3.14.4. From each script's own directory run the indicated command. Each row lists the observed case counts for 2, 3, 4 and 5 vertices in that order.

| Source diagnostic | Command | Cases, all passed |
|---|---|---|
| [Refund identity](https://github.com/LamKappa/research-results/blob/d81f9b1c5907b02ae3832c5c0d539a9af8f33d51/results/steiner-forests/k-sum/refund.py) | `python3 -BI refund.py` | 3, 144, 6435, 351780 |
| [Two-way exchange](https://github.com/LamKappa/research-results/blob/dcefc381887b9737ac42cf1a87d886029a02fdc6/results/steiner-forests/k-median/exchange.py) | `python3 -BI exchange.py` | 2, 51, 3726, 557816 |

The first script compares exhaustive feasible deletions for a star insertion with (5) for weights in $\{0,1,3\}$. The second tests existence of a two-way group by enumeration. Neither implements the full approximation algorithm. They do not validate general claims or running times.

The [build commands](README.md#build-and-cite) were run in two clean directories with pdfTeX 1.40.29 from TeX Live 2026. The resulting PDFs were byte-identical on this installation. The last passes reported no missing references or overfull boxes. Every page of the revised 15-page PDF was rendered with Poppler and inspected. The checks also covered equation and figure references, bibliography entries, embedded fonts, text extraction, internal link destinations and PDF metadata. Other TeX distributions can produce different bytes.
