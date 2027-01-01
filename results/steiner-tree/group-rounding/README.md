# A 23/18-Approximation for Steiner Tree

**AI research candidate · steiner-tree/group-rounding/v2 · Manuscript version 2 · 1 January 2027**

For Steiner Tree, also known as the Steiner problem in graphs, we give a deterministic polynomial bit-time algorithm on finite undirected graphs with nonnegative rational edge costs and any terminal set. The benchmark is the minimum cost of a connecting edge set. When this cost is positive and finite, the returned tree costs strictly less than $23/18$ times that minimum.

This revision changes the exposition only. The [previous text](https://github.com/LamKappa/research-results/blob/a6373f05e7157d174de667cb852da9c7be913a31/results/steiner-tree/group-rounding/paper.pdf) and the [verification record](verification.md) distinguish the manuscript and evidence versions.

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean statement](formal/DD/Finish.lean#L49) · [Build](formal/README.md#build) · [Verification](verification.md) · [AI research path](research/route.md)

## Results

**Theorem 1.1.** The output consists of original edge IDs, charged once. The algorithm reports infeasibility exactly. At zero optimum it returns a zero-cost solution. The empty terminal set gives empty support and a single terminal gives the vertex alone. The graph may contain parallel edges, loops, isolated vertices and zero costs. A [single program](formal/Candidate.lean#L13) supplies both the bit-time bound and the tree.

**Theorem 2.1.** For one group with the stated clock constraints, the [integrated minimum reconnection cost](formal/DD/Minimum.lean#L28) is at most $23/18-10^{-11}$ times the cost of a connecting support. The edge costs are nonnegative reals. Independent exponential clocks mark sets of members. The total rate at each member is one. For every nonempty subset of the group, the rate meeting that subset plus the rate containing it must be at least two. Marks at different members can be dependent.

**Theorem 2.2.** The [rounding bound](formal/DD/Core.lean#L22) uses this same coefficient for every feasible real vector of the rooted group LP. The deterministic [purchase rule](formal/DD/FixedVector.lean#L13) uses at most one step per nonroot terminal. The graph algorithm obtains suitable rational rates itself.

**Theorem 5.1.** The [outside-leaf extension](formal/Exterior.lean#L447) covers an additional label sharing the same clocks. It requires only its singleton rate to be one. The nonnegative one-time exit fee is at most three tenths of the distance to a nearest internal leaf. The fee applies when the exterior label is marked and the outlet is used.

## What changes

[Li, Zeng, Zhang and Zhang](https://arxiv.org/abs/2612.27841v1) give the rooted group LP, the clock purchases and a deterministic 1.288 guarantee. Their footnote 2 reports a stronger analysis without giving its proof in that version. We use their LP rows in a new estimate on a comparison tree. Multiple contacts can be useful in a descent, but shared clocks can make several contacts unavailable together. Simultaneous marks earlier in the same experiment help pay for that loss. A price depending on a distance gap isolates chains where one more rerouting is needed.

The group size limit uses $W=10^{13}$ offsets and $\rho=2^W$. This is a theoretical polynomial-time guarantee. The [earlier 1.385 paper](https://github.com/LamKappa/research-results/tree/steiner-tree/approximation/v2/results/steiner-tree/approximation) also compares to the **hypergraphic partition LP**. That result has its own scope. No 23/18 bound on that relaxation or on the bidirected cut LP is claimed here.

## Proof and computation

Start with Sections 1–4 for the graph algorithm, then Section 5 for the three connection modes. Section 14 explains the [price data](certificates/prices.json) and their proof certificates. Run the [unpacked checker](check_certificate.py) with Python 3.11 or later. It tests the finite inequalities. The all-depth and machine arguments have separate proofs.

```sh
python3 -BI check_certificate.py
```

The [Lean guide](formal/README.md) separates the readable source from the 176 certificate batches and gives a memory-conscious build order. The outside-leaf statement requires one additional compile after the main build.

## Earlier versions used

The [component and facility budget paper, proof release v2](https://github.com/LamKappa/research-results/tree/bcbbf0ba87a9de36fa03da0c368ec012781b7157/results/steiner-forests/paper) supplies common graph, arithmetic and four-tape code. We adapt sparse data and original-edge readback from the [previous Steiner Tree project](https://github.com/LamKappa/research-results/tree/dd4a88a081edc876e56415346d689b4650221f88/results/steiner-tree/approximation). The [Steiner Forest v3 code](https://github.com/LamKappa/research-results/tree/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation) supplies the physical-edge and replacement interfaces. The [compatibility proof](formal/DD/Physical.lean#L39) uses that replacement rule. The ratio proof does not import a Steiner Forest approximation theorem. See [notices and source hashes](NOTICE.txt).

## Building and citing the paper

The [TeX source](paper.tex) is self-contained. Use pdfLaTeX with Latin Modern and the packages listed in the preamble. Compile in a clean directory until the references are stable. The resulting paper has 41 pages. The two diagrams and bibliography are included in the source.

```sh
export TZ=UTC SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1
for i in 1 2 3 4; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex || exit 1
done
```

## Suggested citation

*A 23/18-Approximation for Steiner Tree*. AI-generated research manuscript, version 2, 1 January 2027. [GitHub steiner-tree/group-rounding/v2](https://github.com/LamKappa/research-results/tree/steiner-tree/group-rounding/v2/results/steiner-tree/group-rounding).

Chang Xu (LamKappa) set the research goal, suggested the transfer from Steiner Forest and requested formal verification. He maintains this release. OpenAI models working through Codex developed the arguments, manuscript and code. Further AI checks, including reviews by models that did not write the manuscript, can share blind spots. No human proof review is claimed. No human mathematical authorship, peer review or priority claim is intended.

The [first edition](https://github.com/LamKappa/research-results/tree/steiner-tree/group-rounding/v1/results/steiner-tree/group-rounding) supplies the original notices and the proof project. The same terms apply to this revision. Original text, figures and data are offered under CC BY 4.0 and original software under Apache-2.0, to the extent applicable rights are held. See [license scope](LICENSE.md). For corrections give the release identifier, exact claim and first disputed step in a [public issue](https://github.com/LamKappa/research-results/issues) without private material. Check the [current topic page](https://github.com/LamKappa/research-results/blob/main/results/steiner-tree/README.md) for updates.

## Human review and AI use

**1 January 2027.** The human contributor has reviewed and understood the group-rounding approach to Steiner Tree. This statement concerns the overall algorithm and does not imply complete understanding of the 23/18 analysis.

AI tools contributed to the proof and its formalization. See the [statement map and verification limits](verification.md).
