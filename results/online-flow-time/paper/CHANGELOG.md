## v3 · exposition · 1 January 2027

Manuscript version 2. The revised manuscript follows the list model into the gradual-revelation model and distinguishes the results for a common list from those for job-specific lists. The mathematical results and proofs are unchanged. [Paper](paper.pdf) · [Previous text](https://github.com/LamKappa/research-results/blob/2c9f4ebb4fc14caafcefdf2778d861cd5fbc4fa9/results/online-flow-time/paper/paper.pdf) · [Verification](verification.md)

## v2 · editorial · 23 December 2026

The result page now renders the index in the explanation of Theorem 1. The catalog lists the operations result under gradually revealed jobs. Cite [paper v1](https://github.com/LamKappa/research-results/releases/tag/online-flow-time/paper/v1) for the unchanged paper and Lean proofs.

## v1 · initial · 23 December 2026

For preemptive scheduling on a unit-speed machine, each job reveals a finite list of possible processing times. If each list has at most m entries and span at most μ, the optimal deterministic and randomized competitive ratios for total flow time both have order min(m, μ).

The same paper gives a 24(1 + m) guarantee for sequentially revealed operations without size estimates in the integer-slot model. The randomized lower bound for this operations problem is due to Lindermayr, Schäfer, Schlöter and Stougie (ESA 2026, Theorem 27). The exact common-pair result and the deterministic lower bound for job-specific pairs have different hypotheses.

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Lean theorem](formal/OFT/Main.lean#L45) · [Verification](verification.md).
