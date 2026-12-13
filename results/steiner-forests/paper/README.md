# Witness Exchanges for Steiner Forests with Component or Facility Budgets

**steiner-forests/paper · v1 · AI research candidate**

[Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Verification](verification.md) · [Live status](https://github.com/LamKappa/research-results/blob/main/results/steiner-forests/README.md) · [History](CHANGELOG.md)

This paper gives a unified treatment of minimum q-Steiner forest (k-Sum-of-Steiner) and k-median Steiner forest. Both problems allow paths to share purchased edges. The first budget counts components and the second counts open sites. Both budgets are input parameters on finite undirected graphs with nonnegative rational costs. There are no prescribed demand pairs.

## Results and sources

The identifiers refer to the original notes. The paper includes the shared lemmas and the full arguments for both models.

- **K1 and K2, Sections 2–5.** For every rational $0<\varepsilon\le1$, K1 constructs exactly $k$ terminal trees and a partition dual of value $D$ with $D\le\mathrm{OPT}\le C\le(\ln4+\varepsilon)D$, or detects infeasibility. Its deterministic bit bound is $2^{2^{O(1/\varepsilon)}}\operatorname{poly}(L)$. K2 bounds the integrality gap of the capped partition LP by $\ln4$. The component-count convention with at most $q=k$ trees has the same optimum by splitting. See [*A partition certificate for k-Sum-of-Steiner*, `steiner-forests/k-sum/v1`](https://github.com/LamKappa/research-results/blob/d81f9b1c5907b02ae3832c5c0d539a9af8f33d51/results/steiner-forests/k-sum/proof.md).
- **F1 and F2, Sections 2, 6 and 7.** For each fixed rational $0<\varepsilon\le1$, F1 detects infeasibility or opens at most $k$ facilities and builds a network in deterministic polynomial bit time. Its total cost is at most $(\ln4+\varepsilon)C^\ast+F^\ast$, with edge and opening costs from one optimum. The polynomial degree can depend on precision. F2 groups connected blocks of one tree into exchanges that preserve the other tree's red-edge count at a common root. See [*Balanced tree exchanges for k-median Steiner forest*, `steiner-forests/k-median/v1`](https://github.com/LamKappa/research-results/blob/dcefc381887b9737ac42cf1a87d886029a02fdc6/results/steiner-forests/k-median/proof.md).

## How the models relate

F1 studies facility location with a strict facility budget and opening costs. Each client needs a path to an open site. There is no per-site capacity and no separate assignment charge. [Lai and Xu](https://doi.org/10.1016/j.ejor.2015.10.003) study the case of zero opening costs.

When the sites and clients are exactly the terminals ($W=J=T$), opening is free and $1\le k\le |T|$, the two optimal costs agree. Open one terminal per tree in a k-Sum-of-Steiner solution. Conversely, remove cycles and trees without clients from a facility solution. Each remaining tree contains an open site, so there are at most $k$ trees. Cut edges between terminals until exactly $k$ trees remain. Nonnegative costs ensure that splitting cannot increase the cost.

Section 1.2 compares the bounds with [Ravi, Theorem 1](https://doi.org/10.1016/0020-0190(94)00034-4) and the zero-opening-cost result of Lai and Xu. This edition retains the mathematical statements of the two notes and gives a common proof framework. No priority claim is made.

## Build and cite

Use a full TeX Live 2026 installation with pdfLaTeX, New PX text and math fonts, PGF/TikZ, microtype and the standard LaTeX packages listed in the preamble. From a directory containing `paper.tex` run

```sh
mkdir -p build
for pass in 1 2 3; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error -output-directory=build paper.tex
done
```

The result is `build/paper.pdf`, 15 A4 pages. The source contains all three vector figures and the bibliography. No external drawing files or bibliography processor are needed.

Cite [*Witness Exchanges for Steiner Forests with Component or Facility Budgets* (2026), `steiner-forests/paper/v1`](https://github.com/LamKappa/research-results/tree/steiner-forests/paper/v1/results/steiner-forests/paper) and the relevant claim identifier. OpenAI models working through Codex developed the arguments, prepared the manuscript and performed informal checks. LamKappa maintains the release and claims no authorship. No human proof review, formal verification, peer review or institutional endorsement is claimed.

The original text, figures and LaTeX source are offered under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) to the extent applicable rights are held. Give the title, version, source and license, and identify any changes. Cited works retain their own terms. The separate diagnostic scripts in the two notes carry Apache-2.0 licenses.

[Report a public error](https://github.com/LamKappa/research-results/issues) with the version, claim and first disputed step. Keep sensitive information out of public reports.
