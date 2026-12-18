# Disclosure on AI use

**AI research candidate · v1 · Manuscript dated 17 December 2026**

The research was directed by a user investigating how an algorithm can discover which required pairs should be connected together. OpenAI Codex was used in the research process, including the preparation of this manuscript. Chang Xu was substantially involved in the research, including setting the problem and proposing directions. This is a provisional contribution statement; a detailed account of the human contributions is being prepared. No statement of human verification or personal authorship is inferred from that direction.

| Work | AI contribution | Limits |
| --- | --- | --- |
| Ideas and derivation | Developed the common comparison, tests on subsets of demand names, joint charges for stopping and purchases, and the recursive and LP arguments. | The key claims are stated explicitly in the [paper](paper.pdf). No priority assessment is claimed. |
| Counterexamples and boundary cases | Checked proposed interfaces against small configurations, including the role of still-distinct vertices in the trial and the effects of committing to particular demand names. | A finite example alone does not support a uniform ratio. |
| Writing and references | Drafted the English paper, diagrams and cross-references, and compared the scope to the papers cited in Section 1. | The literature comparison is limited to identified sources. |
| Formalization | Constructed the Lean development, including pricing, the matrix and the time model, and wrote reproduction and rational verification scripts. | The natural-language statements require interpretation. The checked time program is an existence result for specified input and output formats. |
| Review | Separate AI reviewers who did not write the proof under review checked the mathematical arguments and program interfaces. An independent AI source rebuild reused the same toolchain and public dependency objects. | Shared systems may correlate errors. [Verification](verification.md) distinguishes the checks. |

No human proof review is claimed. No peer review, institutional endorsement or priority is claimed.
