# Contributions and review

**AI research candidate · steiner-forests/integer-optimum/v3**

## Research direction

Chang Xu initiated and directed this investigation. Xu asked how to decide which prescribed pairs should share a tree when the optimum partition is unknown, proposed and revised recursive splitting procedures, and advocated repricing the remaining connections after purchases. He pressed for a joint cost bound against the same optimum. He challenged counterexamples by checking whether all choices allowed by the algorithms had been tested. He introduced variants with intermediate vertices and an alternative shared path that led the team to abandon one proposed simplification.

Xu directed the search for structural improvements on general instances. He pointed the team to work on Steiner tree rounding, asked for methods that handle shared paths without charging for them repeatedly, and requested formalization and independent checking. The account of the earlier work draws on the [contribution record for the preceding forest paper](https://github.com/LamKappa/research-results/blob/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation/AI.md). Chang Xu maintains the release under the account LamKappa.

## Development

AI systems, including OpenAI Codex, developed the specific constructions, proofs and quantitative estimates. They built on the [earlier forest algorithm](https://github.com/LamKappa/research-results/tree/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation) and the literature credited in the manuscript. They devised the changes in the stopping trials, the analysis of two endpoints of a common demand, and the pricing and eligibility rules. They used repeated maximum closures to obtain a response with an explicit error budget, computed the rational certificate, and implemented the Lean proofs and verification tools. AI systems also prepared the manuscript and supporting files.

## Sources of ideas

The work on active components by [Gupta and Traub](https://arxiv.org/abs/2511.18460) and the use of width in [Groß et al.](https://arxiv.org/abs/1707.02753) informed the earlier comparison. The [cut-space approach of Cheshm Jahan, Keshavarz Hedayati, Safari and Shahrezaei](https://prove2.me/missions/Improved_Steiner_Forest_Approximation_via_Cut_Spaces) informed the use of demand coordinates to justify deletions. The rounding analysis of [Li, Zeng, Zhang and Zhang](https://arxiv.org/pdf/2612.27841v1#page=20) motivated the study of first contacts and correlated clocks. That work concerns one terminal set. The proof here tracks the cost of keeping separate forest components connected to what they need.

The team also investigated chronological packing after reading [Correia's manuscript](https://github.com/Toolbloxindex/solved-problems/blob/main/research/steiner-forest-39-20-approximation/paper.tex) and compared our search for a finite set of offsets with finite range witnesses in [work on Forest-BCR](https://github.com/kchromatic/forest-bcr-lean). Those comparisons do not supply a numerical guarantee used in this proof. The [first version’s research path](https://github.com/LamKappa/research-results/tree/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/research) records the branches retained at that stage.

## The joint result

Chang Xu proposed bringing the deterministic and LP guarantees together and requested verification of the resulting theorem. The revised proof keeps the original algorithm. AI systems developed the LP extension, supplied the new proofs and code, rewrote the article and prepared the verification records. This work included the mean before selecting a replay, the child subsets for a fixed refund vector, the support on the uncontracted graph and the sparse output proof. The [scope note](proof.md#scope-of-the-physical-comparison) distinguishes two clarifications of the earlier proof from the LP result.

Chang Xu reviewed the algorithm and understands the ideas behind the forest construction. This describes his understanding of the overall method, without claiming the same depth of understanding for every proof step. The independent checks of the AI-developed arguments and their Lean formalizations are described below.

## Review boundary

Independent AI readers examined the structure and the technical claims. A reviewer who did not implement the extension reconstructed the 36 new modules from the frozen sources and independently wrote and checked 20 specification and boundary assertions. Both builds of the extension used the same toolchain on the same machine and reused previously checked project objects. Other AI readers checked the two auxiliary hypotheses against the earlier applications and the formal statements. See the [evidence and limits](verification.md).

The acknowledgments in the article cover technical ideas from earlier work. The [reference notes](verification/sources.md) distinguish historical comparisons from actual derivations. No full human proof review, external peer review or priority determination is claimed. AI reviews may share blind spots. See [the research path](research/route.md) and [the licensing terms](LICENSE.md).
