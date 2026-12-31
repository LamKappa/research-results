# Contributions and review

**AI research candidate · steiner-forests/integer-optimum/v1**

## Research direction

Chang Xu initiated and directed this investigation. Xu asked how to decide which prescribed pairs should share a tree when the optimum partition is unknown, proposed and revised recursive splitting procedures, and advocated repricing the remaining connections after purchases. He pressed for a joint cost bound against the same optimum. He challenged counterexamples by checking whether all choices allowed by the algorithms had been tested. He introduced variants with intermediate vertices and an alternative shared path that led the team to abandon one proposed simplification.

Xu directed the search for structural improvements on general instances. He pointed the team to work on Steiner tree rounding, asked for methods that handle shared paths without charging for them repeatedly, and requested formalization and independent checking. The account of the earlier work draws on the [contribution record for the preceding forest paper](https://github.com/LamKappa/research-results/blob/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation/AI.md). Chang Xu maintains the release under the account LamKappa.

## Development

AI systems, including OpenAI Codex, developed the specific constructions, proofs and quantitative estimates. They built on the [earlier forest algorithm](https://github.com/LamKappa/research-results/tree/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation) and the literature credited in the manuscript. They devised the changes in the stopping trials, the analysis of two endpoints of a common demand, and the pricing and eligibility rules. They used repeated maximum closures to obtain a response with an explicit error budget, computed the rational certificate, and implemented the Lean proofs and verification tools. AI systems also prepared the manuscript and supporting files.

## Sources of ideas

The work on active components by [Gupta and Traub](https://arxiv.org/abs/2511.18460) and the use of width in [Groß et al.](https://arxiv.org/abs/1707.02753) informed the earlier comparison. The [cut-space approach of Cheshm Jahan, Keshavarz Hedayati, Safari and Shahrezaei](https://prove2.me/missions/Improved_Steiner_Forest_Approximation_via_Cut_Spaces) informed the use of demand coordinates to justify deletions. The rounding analysis of [Li, Zeng, Zhang and Zhang](https://arxiv.org/pdf/2612.27841v1#page=20) motivated the study of first contacts and correlated clocks. That work concerns one terminal set. The proof here tracks the cost of keeping separate forest components connected to what they need.

The team also investigated chronological packing after reading [Correia's manuscript](https://github.com/Toolbloxindex/solved-problems/blob/main/research/steiner-forest-39-20-approximation/paper.tex) and compared our search for a finite set of offsets with finite range witnesses in [work on Forest-BCR](https://github.com/kchromatic/forest-bcr-lean). Those comparisons do not supply a numerical guarantee used in this proof. The [research path](research/route.md) records the main branches that were retained.

## Review boundary

Separate AI reviewers checked the claims and the correspondence between the mathematics and the software. An AI reviewer who did not write the proof rebuilt the project from source. Other checks covered the numerical inequalities, statement types, program, exposition, attribution and diagram. See [verification](verification.md) for the objects checked and remaining limitations. AI reviews can share blind spots. No human proof review is claimed for the manuscript as a whole. No peer review, institutional endorsement or priority is claimed.
