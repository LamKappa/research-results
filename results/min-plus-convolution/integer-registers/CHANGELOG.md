## v6 · exposition · 1 January 2027

Manuscript version 2. The revised text explains why retaining one maximizing pair during refinement is enough for a witness but not for counting ties. It separates the two counting methods and their costs. The mathematical results and proofs are unchanged. [Paper](paper.pdf) · [Previous text](https://github.com/LamKappa/research-results/blob/a74874c570bafd7225bb48c008e8c64653eee929/results/min-plus-convolution/integer-registers/paper.pdf) · [Verification](verification.md)

## v5 · route · 2026-12-16

The [AI research path](research/route.md) replaces the v4 web supplement. It traces the two counting methods and the changes to the cost analysis during formalization. The v1 paper and v3 Lean proofs are unchanged.

## v3 · evidence · 2026-12-16

Added Lean proofs of [Theorem A](formal/Evidence/TheoremA.lean#L81) and [Theorem B](formal/Evidence/TheoremB.lean#L16) on signed binary arrays. Both give the output and the time bound for the same run in Model A. The second proof uses one prime per occupied band. See [the comparison with the paper and the replay results](verification.md). The v1 manuscript and TeX are unchanged.

## v2 · editorial · 2026-12-16

GitHub rejected the operator command in eight formulas on the home, topic and result pages. Their Markdown now uses upright text for the same functions. No claim or proof has changed. Cite [v1](https://github.com/LamKappa/research-results/releases/tag/min-plus-convolution/integer-registers/v1) for the paper and Lean proofs. The PDF, TeX and all Lean project files retain their v1 checksums.

## v1 · initial · 2026-12-16

The [paper](paper.pdf) gives two deterministic bounds for integer min-plus convolution with unbounded integer registers. Both return every value, one original-index witness per value and the exact tie counts. The [Lean project](formal/README.md) covers Theorem A's binary program and finite charges. Its bit-cost interpretation and asymptotic bound use paper arguments. Theorem B is a separate paper proof. See the [verification record](verification.md) for the replay scope and limits. Neither bound is claimed for a short-word Word RAM or for arbitrary real inputs.
