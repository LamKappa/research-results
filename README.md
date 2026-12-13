# Research notes

Selected AI-generated arguments in theoretical computer science and combinatorial optimization. The notes are shared for scrutiny, reuse and correction.

**Review status** · These are AI research candidates. OpenAI models working through Codex developed the arguments and wrote the notes. LamKappa curates this collection. The checks recorded here are model reviews and bounded computations. No human proof review or peer review is claimed.

## Steiner forests

[Compare the two models](results/steiner-forests/README.md)

| Research note | Problem and contribution |
| --- | --- |
| [k-Sum-of-Steiner (minimum q-Steiner forest)](results/steiner-forests/k-sum/README.md) | Find a minimum-cost Steiner forest with exactly k components covering all terminals, with a terminal in each component and no prescribed demand pairs. The approximation algorithm also returns a dual lower bound. |
| [k-median Steiner forest](results/steiner-forests/k-median/README.md) | Open at most k facilities and connect every client to an open site. A grouped exchange preserves the facility budget during local search. |

In clustering terms, the first problem partitions the terminals into k nonempty groups to minimize the sum of the minimum Steiner tree costs. The name *minimum weight k-Steiner forest* here refers to the component-count version.

## How to read a note

Start with the exact claim and model. Each entry links to a complete argument, a verification record, a short AI disclosure and the terms for reuse. The verification record separates a mathematical argument from what a small executable check can establish.

## Credit and corrections

A model's output alone cannot establish correctness or originality. How quickly it produced an argument says little about the difficulty of the problem or the value of earlier work. No priority claim is intended.

Cite the specific note and version. The repository citation describes the catalog. [Reuse terms](LICENSE.md) vary by material.

Please [report an error or missing reference](https://github.com/LamKappa/research-results/issues) with the tag, claim ID and first disputed step. For sensitive matters, request a private channel without posting details. Substantive corrections will be linked from the affected problem page and recorded in the release history.
