# Witness Exchanges for Steiner Forests with Component or Facility Budgets

**steiner-forests/paper · v4 · AI research candidate**

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean guide](formal/README.md) · [Main statements](formal/Steiner.lean) · [Verification](verification.md) · [Research path](research/route.md) · [Live status](https://github.com/LamKappa/research-results/blob/main/results/steiner-forests/README.md) · [History](CHANGELOG.md)

This paper studies minimum q-Steiner forest (k-Sum-of-Steiner) and k-median Steiner forest. In both problems an algorithm buys edges of a finite undirected graph. Paths may share a purchased edge at no further cost. The budget is part of the input and there are no prescribed demand pairs.

**Asset edition v4.** This edition adds a diagram tracing the exchange rules and the verification of bit complexity. Web edition v3 corrected the display of the K1 time bound. The [v1 manuscript](https://github.com/LamKappa/research-results/tree/f945319d20729eb1b305760db42f7fb8f3b7b0bc/results/steiner-forests/paper) is unchanged, including the version and disclosure it carried on publication. The [v2 release](https://github.com/LamKappa/research-results/blob/bcbbf0ba87a9de36fa03da0c368ec012781b7157/results/steiner-forests/paper/README.md) added Lean proofs supporting all four principal statements. The proofs of K1 and F1 count transitions on four tapes from the input bits through the complete output. Some proofs and search procedures differ from the paper. The [guide](formal/README.md) explains the differences and the [verification record](verification.md) gives the scope of the checks.

## Results

Inputs may have zero costs and disconnected components. Numerical fields are binary, edge and opening costs are nonnegative rationals, and $0<\varepsilon\le 1$ is rational. Both algorithms detect infeasibility. The cost $C$ refers to the edges actually delivered.

**Component budget, Sections 2–5.** K1 returns exactly $k$ trees covering the $n$ terminals, with at least one terminal in each tree. Singletons count. It also returns a feasible partition dual of value $D$ on a chain of at most $n-k$ rows. For the capped partition relaxation,

$$
D\le \mathrm{LP}_k\le \mathrm{OPT}\le C\le (\ln 4+\varepsilon)D.
$$

One deterministic algorithm has bit complexity $2^{2^{O(1/\varepsilon)}}\mathrm{poly}(L)$, with an input exponent independent of precision. K2 gives $\mathrm{OPT}\le (\ln 4)\mathrm{LP}_k$ for every feasible instance. The original note is [*A partition certificate for k-Sum-of-Steiner*, v1](https://github.com/LamKappa/research-results/blob/d81f9b1c5907b02ae3832c5c0d539a9af8f33d51/results/steiner-forests/k-sum/proof.md).

**Facility budget, Sections 2, 6 and 7.** F1 treats facility location with a strict facility budget and opening costs. Every client must reach an open site on purchased edges. At most $k$ sites may open, with no capacity limits or separate assignment charges. For each fixed precision, the algorithm takes deterministic polynomial bit time. If $C^\ast$ and $F^\ast$ are the edge and opening costs of the same optimum, the **total** output price satisfies

$$
C+\phi(O)\le (\ln 4+\varepsilon)C^\ast + F^\ast .
$$

F2 partitions two spanning trees with disjoint edge IDs and equal red counts into matched exchanges. Each insertion uses at most $p+1$ connected blocks of the comparison tree, each of size at most $p$ with at most one red edge. Each exchange preserves the red count against the same original tree. All red edges meet a common root, which may also have blue edges. See [*Balanced tree exchanges for k-median Steiner forest*, v1](https://github.com/LamKappa/research-results/blob/dcefc381887b9737ac42cf1a87d886029a02fdc6/results/steiner-forests/k-median/proof.md).

## How the budgets relate

[Ravi, Theorem 1](https://doi.org/10.1016/0020-0190(94)00034-4) uses at most $q=k$ trees. For $1\le k\le n$, a forest with too few terminal components has a path between two terminals in one tree. Cutting that path increases the count by one at no additional cost. [Lai and Xu](https://doi.org/10.1016/j.ejor.2015.10.003) study the zero-opening-cost facility setting. Section 1.2 discusses both comparisons.

If sites and clients are exactly the terminals and opening is free, open one terminal per tree. Conversely, remove cycles and components without clients from a feasible facility network. Each remaining component needs an open site, so there are at most $k$ trees. Splitting gives exactly $k$ trees. This explains why the two optima coincide in this setting.

## Reproduce and cite

To check the Lean statements with the pinned toolchain and dependencies, start in this directory and run

```sh
cd formal
lake --wfail build Steiner
```

The proof establishes existence of the finite transition tables. It does not distribute those tables or report a practical solver benchmark. The algorithms can enumerate very large lists even for small graphs.

For the paper, use pdfLaTeX with TeX Live 2026, New PX, PGF/TikZ, microtype and the packages in the preamble. From the directory containing `paper.tex` run

```sh
mkdir -p build
for pass in 1 2 3; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error -output-directory=build paper.tex
done
```

The result is a 15-page A4 paper in `build/paper.pdf`. The source contains all three vector figures and the bibliography.

Cite [*Witness Exchanges for Steiner Forests with Component or Facility Budgets* (2026), `steiner-forests/paper/v2`](https://github.com/LamKappa/research-results/tree/steiner-forests/paper/v2/results/steiner-forests/paper) and the claim identifier. The manuscript is v1. The formal evidence is v2.

OpenAI models working through Codex developed the arguments, manuscript, formalization and checks. LamKappa maintains the release and claims no authorship. No human proof review, peer review, priority or institutional endorsement is claimed.

The original text, documentation, figures and LaTeX source are offered under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original Lean code and project configuration are provided under [Apache-2.0](licenses/Apache-2.0.txt). Both statements apply to the extent applicable rights are held. Credit the title, version, source and license, and identify changes. Cited works and external dependencies retain their own terms.

[Report a public error](https://github.com/LamKappa/research-results/issues) with the version, claim and first disputed step. Keep sensitive information out of public reports.
