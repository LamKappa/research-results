## v6 · exposition · 1 January 2027

Manuscript version 3. The revision separates the bound for every deterministic rule from the analyses of individual rules. It distinguishes a cap on the entire input from a threshold for small items. The mathematical results and proofs are unchanged. [Paper](paper.pdf) · [Previous text](https://github.com/LamKappa/research-results/blob/9faec16e666f560c375e0f5a47dd87b61df2a8cc/results/online-bin-packing/dispatch-deadlines/paper.pdf) · [Verification](verification.md)

## v5 · route · 2026-12-16

The [AI research path](research/route.md) distinguishes the original unrestricted analysis, the extension to bounded item sizes and the subsequent proof of dispatch behavior. The entry also removes a spacing command from the product in the lower bound to prevent a stray comma on GitHub. The v2 paper and v4 Lean evidence are unchanged.

## v4 · evidence · 2026-12-16

Added [direct proofs of Theorems 1–7 and Lemma 1](formal/Candidate/Dispatch.lean). The evidence now includes dated dispatches, preservation of the online bin count and offline minimum, and the volume inequalities. The two-bin load condition in Lemma 1 follows from Any-Fit. The paper, attribution and previously released Lean sources are unchanged. Cite the [v2 paper](https://github.com/LamKappa/research-results/releases/tag/online-bin-packing/dispatch-deadlines/v2) and this v4 evidence.

## v3 · editorial · 2026-12-14

Fixed the display of the maximum in the web summaries of Theorem 7. Cite [version 2](https://github.com/LamKappa/research-results/releases/tag/online-bin-packing/dispatch-deadlines/v2) for the paper and Lean proofs. The PDF, TeX, code and all claims are unchanged.

## v2 · extension · 2026-12-14

[Theorem 7](paper.pdf) on page 13 adds the exact deterministic ratio for every item size cap. First-Fit attains it, even against competitors that know the cap. Appendix C proves the matching lower bound for caps at most one third. The [verification record](verification.md) maps the paper to the Lean project. Theorems 1–6 retain their numbers. [Version 1](https://github.com/LamKappa/research-results/releases/tag/online-bin-packing/dispatch-deadlines/v1) remains available with its original files.

## v1 · initial · 2026-12-14

The [paper](paper.pdf) proves a matching lower bound for arbitrary deterministic rules, characterizes optimality for fixed pairwise comparisons, and analyzes size cutoffs and priority rules. The [verification record](verification.md) maps the six theorems to Lean and records the prior Best-Fit announcement as recalled by a contributor.

