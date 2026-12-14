# A 1.385-Approximation for Steiner Tree

**steiner-tree/approximation · v1 · 14 December 2026 · AI research candidate**

For Steiner Tree, also called the Steiner problem in graphs, we give a deterministic 1.385-approximation in polynomial bit time. The input is a finite undirected graph with nonnegative rational edge costs and a terminal set. The objective is to buy a minimum-cost tree containing all terminals. Other vertices may be used. The returned tree satisfies the same bound against the hypergraphic partition LP.

[Paper, 24 pages](paper.pdf) · [LaTeX](paper.tex) · [Lean theorem](formal/ST/Addendum/Readback.lean#L48) · [Certificate checker](check_certificate.py) · [Verification](verification.md) · [Live status](https://github.com/LamKappa/research-results/blob/main/results/steiner-tree/README.md) · [History](https://github.com/LamKappa/research-results/blob/main/results/steiner-tree/approximation/CHANGELOG.md)

## Results

**Theorem 1.** The algorithm detects infeasibility. On a feasible instance, let $C$ be the cost of the returned original edge IDs, each paid for once. Write $L$ for the partition LP minimum and $\mathrm{OPT}$ for the minimum tree cost. Then

$$
\mathrm{OPT}\le C\le \lambda L\le\lambda\,\mathrm{OPT},\qquad
\lambda=\left(\ln 4-\frac{1306}{10^6}\right)\frac{1+10^{-6}}{1-10^{-6}}<1.38499114<\frac{277}{200}.
$$

The ratio is strictly below 1.385 at positive optimum. A zero optimum gives a zero-cost answer. With no terminals the output is empty. A single terminal gives that vertex alone. Loops, parallel edge IDs, disconnected graphs, isolated vertices, repeated terminal entries and unreduced valid fractions are allowed.

**Proposition 2.** On feasible instances, one LP uses every terminal subset of size at least two at its cheapest tree cost. The other uses physical trees with at least two leaves, all leaves terminal and no terminal internal. Both use real nonnegative weights and every partition inequality, with no total-rank equality. Both attain the same minimum. The very same original tree is compared to **every** feasible vector. The algorithm needs no LP input. No bound for the bidirected cut LP is claimed.

## How the saving works

A tree on the terminals records which links share each paid edge copy. The search gives a rebate when it can later move an endpoint along a surviving link. Sections 4–6 price each link before seeing the deletion request. The order of the three repairs in Section 6.6 matters. Figure 3 shows two requests for which opposite reconnections are forced.

Sections 7–8 coordinate the rebates on one insertion tree. A finite inequality, extended to all depths, saves $1306/10^6$ per unit cost relative to $\ln 4$. This covers the losses from the height bound and the stopping tolerance. Random choices occur only in the proof. The deterministic search enumerates a fixed family of templates with an alphabet of size $2^{1000001}$. The constants and exponent rule out practical use of this enumeration.

## Context

The name and connection objective follow [Dreyfus and Wagner, Section 1](https://doi.org/10.1002/net.3230010302). With nonnegative costs a connecting edge set can be pruned to a tree without paying more. This formulation also allows zero costs.

[Byrka et al., Theorem 21](https://people.idsia.ch/~grandoni/Pubblicazioni/BGRS12jacm.pdf) obtain an expected $\ln 4+\varepsilon$ ratio, [Goemans et al., Theorem 2.5](https://arxiv.org/abs/1111.7280v2) give a deterministic $\ln 4$ rounding bound relative to a supplied fractional solution, and [Traub and Zenklusen, Lemma 3.8 and Theorem 3.10](https://arxiv.org/abs/2107.07403v1) obtain $\ln 4+\varepsilon$ by local search. Their LP comparison uses the restricted directed component LP. The option to move old links lets the search collect rebates and yields a fixed bound strictly below $\ln 4$ on general graphs. Section 2.1 discusses the relation to the static witness objective. We use the partition approach and libraries from [Witness Exchanges for Steiner Forests with Component or Facility Budgets, v2](https://github.com/LamKappa/research-results/tree/steiner-forests/paper/v2/results/steiner-forests/paper). Literature checked on 14 December 2026. No priority claim is made.

## Reproduction

Run the finite check with Python 3.10 or later. It needs only the standard library and the included proof data.

```sh
python3 -BI check_certificate.py
```

To check the formal statements, start with a clean copy and the [pinned Lean toolchain](formal/lean-toolchain) and [Lake manifest](formal/lake-manifest.json). Allow time and disk space for the dependencies on first use.

```sh
cd formal
LEAN_NUM_THREADS=1 lake --no-cache --wfail build ProofBundle
```

The [verification record](verification.md) maps claims to declarations, distinguishes the arithmetic check from the full build and gives measured resources and trust limits. The Lean proof establishes a time bound for a finite machine without distributing its transition table.

To typeset the paper from the entry directory, use pdfLaTeX with TeX Live 2026, New PX, TikZ and the packages listed in the preamble. All three figures and the bibliography are in the source.

```sh
build=$(mktemp -d)
cp paper.tex "$build/"
(
  set -e
  cd "$build"
  export SOURCE_DATE_EPOCH=1797206400 FORCE_SOURCE_DATE=1 TZ=UTC
  for pass in 1 2 3
  do
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error -recorder paper.tex
  done
)
printf '%s\n' "$build/paper.pdf"
```

## Citation, credit and corrections

Cite *A 1.385-Approximation for Steiner Tree* (2026), AI research candidate, [`steiner-tree/approximation/v1`](https://github.com/LamKappa/research-results/tree/steiner-tree/approximation/v1/results/steiner-tree/approximation), with Theorem 1 or Proposition 2 as appropriate.

OpenAI models working through Codex developed the argument, wrote the paper and code, and performed the checks. LamKappa serves solely as release maintainer. No human proof review is claimed. The work has not been peer reviewed.

Original text, figures and TeX source are under CC BY 4.0. Original code and configuration are under Apache-2.0. See [licenses](LICENSE.md) and [upstream credit](NOTICE.txt).

[Report a public error](https://github.com/LamKappa/research-results/issues) with the version, claim and first disputed step. For confidential concerns, use an established private channel to the maintainer. If none is available, request a private channel without posting sensitive details.
