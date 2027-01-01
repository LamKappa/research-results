## v4 · exposition · 1 January 2027

Manuscript version 2. The revision follows the counting step into the randomized and deterministic searches and separates the RAM cost analysis from the recovery of original indices. The mathematical results and proofs are unchanged. [Paper](paper.pdf) · [Previous text](https://github.com/LamKappa/research-results/blob/c66f3616acb3aebff8930f192f22c5b9d4ff4cda/results/3sum/real-ram/paper.pdf) · [Verification](verification.md)

## v3 · route · 2026-12-16

The [AI research path](research/route.md) traces the prescribed matrix entries and the two Real RAM algorithms, including the work needed to account for their running times. The v1 paper, Hexagon version and v2 Lean proofs are unchanged.

## v2 · evidence · 2026-12-16

Added [Real RAM proofs for R, D and S](formal/RealT4/Paper.lean) and the [resource bounds for Lemma P](formal/RealT4/PrescribedRam.lean#L39). The proof connects instruction charges, independent fair bits and the finite bounds to the paper's running times. The v1 PDF and TeX are unchanged. See the [replay record](verification.md) for evidence and limits.

## v1 · initial · 2026-12-14

The [paper](paper.pdf) gives Las Vegas and deterministic algorithms for Real 3SUM on the additive Real RAM. Both recover witnesses for all targets, including the distinct-index version on one list. The [verification record](verification.md) maps the claims to the fixed Lean project and explains the cost model. The analysis does not establish the same bounds on the Word RAM.
