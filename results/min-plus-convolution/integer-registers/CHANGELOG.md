## v2 · editorial · 2026-12-16

GitHub rejected the operator command in eight formulas on the home, topic and result pages. Their Markdown now uses upright text for the same functions. No claim or proof has changed. Cite [v1](https://github.com/LamKappa/research-results/releases/tag/min-plus-convolution/integer-registers/v1) for the paper and Lean proofs. The PDF, TeX and all Lean project files retain their v1 checksums.

## v1 · initial · 2026-12-16

The [paper](paper.pdf) gives two deterministic bounds for integer min-plus convolution with unbounded integer registers. Both return every value, one original-index witness per value and the exact tie counts. The [Lean project](formal/README.md) covers Theorem A's binary program and finite charges. Its bit-cost interpretation and asymptotic bound use paper arguments. Theorem B is a separate paper proof. See the [verification record](verification.md) for the replay scope and limits. Neither bound is claimed for a short-word Word RAM or for arbitrary real inputs.
