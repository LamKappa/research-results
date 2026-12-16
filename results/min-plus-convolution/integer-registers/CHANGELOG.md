## v4 · guide · 2026-12-16

The [standalone question](research/problem.md) gives the input, output and computation model. The [guide](research/development.md) shows how a tie can return at full precision and when a single prime suffices for a batch of counts. The paper remains at v1 and the Lean evidence at v3.

## v3 · evidence · 2026-12-16

Added Lean proofs of [Theorem A](formal/Evidence/TheoremA.lean#L81) and [Theorem B](formal/Evidence/TheoremB.lean#L16) on signed binary arrays. Both give the output and the time bound for the same run in Model A. The second proof uses one prime per occupied band. See [the comparison with the paper and the replay results](verification.md). The v1 manuscript and TeX are unchanged.

## v2 · editorial · 2026-12-16

GitHub rejected the operator command in eight formulas on the home, topic and result pages. Their Markdown now uses upright text for the same functions. No claim or proof has changed. Cite [v1](https://github.com/LamKappa/research-results/releases/tag/min-plus-convolution/integer-registers/v1) for the paper and Lean proofs. The PDF, TeX and all Lean project files retain their v1 checksums.

## v1 · initial · 2026-12-16

The [paper](paper.pdf) gives two deterministic bounds for integer min-plus convolution with unbounded integer registers. Both return every value, one original-index witness per value and the exact tie counts. The [Lean project](formal/README.md) covers Theorem A's binary program and finite charges. Its bit-cost interpretation and asymptotic bound use paper arguments. Theorem B is a separate paper proof. See the [verification record](verification.md) for the replay scope and limits. Neither bound is claimed for a short-word Word RAM or for arbitrary real inputs.
