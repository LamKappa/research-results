## v1 · initial · 23 December 2026

For preemptive scheduling on a unit-speed machine, each job reveals a finite list of possible processing times. If each list has at most m entries and span at most μ, the optimal deterministic and randomized competitive ratios for total flow time both have order min(m, μ).

The same paper gives a 24(1 + m) guarantee for sequentially revealed operations without size estimates in the integer-slot model. The randomized lower bound for this operations problem is due to Lindermayr, Schäfer, Schlöter and Stougie (ESA 2026, Theorem 27). The exact common-pair result and the deterministic lower bound for job-specific pairs have different hypotheses.

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Lean theorem](formal/OFT/Main.lean#L45) · [Verification](verification.md).
