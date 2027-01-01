# A 1.385-Approximation for Steiner Tree

**AI research candidate · steiner-tree/approximation/v6 · Manuscript version 3 · 1 January 2027**

For Steiner Tree, also called the Steiner problem in graphs, we give a deterministic 1.385-approximation in polynomial bit time. The input is a finite undirected graph with nonnegative rational edge costs and a terminal set. The objective is to buy a minimum-cost tree containing all terminals. Other vertices may be used. The returned tree satisfies the same bound against the hypergraphic partition LP.

This revision changes the exposition only. The [previous text](https://github.com/LamKappa/research-results/blob/dd4a88a081edc876e56415346d689b4650221f88/results/steiner-tree/approximation/paper.pdf) and the [verification record](verification.md) distinguish the manuscript and evidence versions.

[Paper, 27 pages](paper.pdf) · [LaTeX](paper.tex) · [Lean theorem](formal/ST/Addendum/Readback.lean#L48) · [Certificate checker](check_certificate.py) · [Lean build](verification.md#lean-build-and-axioms) · [Verification](verification.md) · [Live status](https://github.com/LamKappa/research-results/blob/main/results/steiner-tree/README.md) · [History](https://github.com/LamKappa/research-results/blob/main/results/steiner-tree/approximation/CHANGELOG.md)

[AI research path](research/route.md) · Web version 5 traces the exchange, the pricing error caught before publication and the dependencies of the final proof.

**Web version 3** corrected the display of a product in the inequality below.

**Version 2.** This related-work update adds a [comparison with Hajiaghayi and Hajiaghayi](#concurrent-work) and links to the proof sources. The algorithm, constants, statements, proofs, certificate and Lean project are unchanged from [version 1](https://github.com/LamKappa/research-results/tree/86493b8f66c23894fd6d36a52114b121601a4ba9/results/steiner-tree/approximation).

## Results

**Theorem 1.1.** The algorithm detects infeasibility. On a feasible instance, let $C$ be the cost of the returned original edge IDs, each paid for once. Write $L$ for the partition LP minimum and $\mathrm{OPT}$ for the minimum tree cost. Then

$$
\mathrm{OPT}\le C\le \lambda L\le\lambda \mathrm{OPT},\qquad
\lambda=\left(\ln 4-\frac{1306}{10^6}\right)\frac{1+10^{-6}}{1-10^{-6}}<1.38499114<\frac{277}{200}.
$$

The ratio is strictly below 1.385 at positive optimum. A zero optimum gives a zero-cost answer. With no terminals the output is empty. A single terminal gives that vertex alone. Loops, parallel edge IDs, disconnected graphs, isolated vertices, repeated terminal entries and unreduced valid fractions are allowed.

**Proposition 3.1.** On feasible instances, one LP uses every terminal subset of size at least two at its cheapest tree cost. The other uses physical trees with at least two leaves, all leaves terminal and no terminal internal. Both use real nonnegative weights and every partition inequality, with no total-rank equality. Both attain the same minimum. The very same original tree is compared to **every** feasible vector. The algorithm needs no LP input. No bound for the bidirected cut LP is claimed.

## How the saving works

A tree on the terminals records which links share each paid edge copy. The search gives a rebate when it can later move an endpoint along a surviving link. Sections 4–6 price each link before seeing the deletion request. The order of the three repairs in Section 6.6 matters. Figure 3 shows two requests for which opposite reconnections are forced.

Sections 7–8 coordinate the rebates on one insertion tree. A finite inequality, extended to all depths, saves $1306/10^6$ per unit cost relative to $\ln 4$. This covers the losses from the height bound and the stopping tolerance. Random choices occur only in the proof. The deterministic search enumerates a fixed family of templates with an alphabet of size $2^{1000001}$. The constants and exponent rule out practical use of this enumeration.

## Context

The name and connection objective follow [Dreyfus and Wagner, Section 1](https://doi.org/10.1002/net.3230010302). With nonnegative costs a connecting edge set can be pruned to a tree without paying more. This formulation also allows zero costs.

[Byrka et al., Theorem 21](https://people.idsia.ch/~grandoni/Pubblicazioni/BGRS12jacm.pdf) obtain an expected $\ln 4+\varepsilon$ ratio, [Goemans et al., Theorem 2.5](https://arxiv.org/abs/1111.7280v2) give a deterministic $\ln 4$ rounding bound relative to a supplied fractional solution, and [Traub and Zenklusen, Lemma 3.8 and Theorem 3.10](https://arxiv.org/abs/2107.07403v1) obtain $\ln 4+\varepsilon$ by local search. Their LP comparison uses the restricted directed component LP. The option to move old links lets the search collect rebates and yields a fixed bound strictly below $\ln 4$ on general graphs. Section 2.1 discusses the relation to the static witness objective. We use the partition approach and libraries from [Witness Exchanges for Steiner Forests with Component or Facility Budgets, v2](https://github.com/LamKappa/research-results/tree/steiner-forests/paper/v2/results/steiner-forests/paper). The comparison below concerns the explicit guarantees in the cited versions.

### Concurrent work

[Ilya Hajiaghayi and Mohammad Hajiaghayi, *From Steiner Forest to Steiner Tree: Breaking the ln 4 Barrier*](https://arxiv.org/abs/2612.21415v1) also obtain a deterministic improvement below $\ln 4$. The two works share the idea of anticipating a change to the endpoint of a surviving witness link. Both subtract a discount from the harmonic potential, assign signed prices before the request and pay for the original request under simultaneous exchanges. Page 26 of [this paper](paper.pdf#page=26) matches the links in the two figures and compares the proofs.

- In [their Sections 4–6](https://arxiv.org/pdf/2612.21415v1#page=7), a fixed designated set protects prefixes, the discount reserves the tail cost, and one forest orientation coordinates substitutions. Here Sections 6.1–6.6 split credit between two keys, reprice surviving sites when other users depart, and use successive cuts. The regions of rows and the key sets are separately disjoint. Guards may be shared.
- In [their Sections 7–10](https://arxiv.org/pdf/2612.21415v1#page=15), matchings on paths of chains and stability inequalities lead to the component saving $1/300000$ in Proposition 9.1. Block exchange compares with a restricted integral solution in (50). [Equation (51)](https://arxiv.org/pdf/2612.21415v1#page=25) gives the explicit factor $\ln 4-3\cdot 10^{-6}$ against $\mathrm{OPT}$ for their Theorem 1.1. They also provide [Lean sources](https://github.com/hajiaghayi/Steiner/tree/17d86c2bd400b7b0dace98f335a517a54ee3d532).
- Here Sections 7–8 combine windows at loads one and three. Section 5 converts shifted, truncated prices into a chain of partitions. Theorem 1.1 bounds the same output directly against $L$. After the two losses, $\lambda\approx 1.3849911311$, a net saving of about $0.00130323$ from $\ln 4$.

[Their Section 11](https://arxiv.org/pdf/2612.21415v1#page=26) also discusses adjusting discounts when users leave and packing different changes together. It reports a saving greater than $0.00014$ in a companion manuscript listed as unpublished in [their bibliography, item 11](https://arxiv.org/pdf/2612.21415v1#page=27). This lower bound alone does not rank that manuscript's guarantee relative to Theorem 1.1 here.

The [arXiv v1 submission](https://arxiv.org/abs/2612.21415v1) and this paper's [GitHub v1 release](https://github.com/LamKappa/research-results/releases/tag/steiner-tree/approximation/v1) are both dated 14 December 2026 (UTC). These are different events. We draw no conclusion about priority. Public records checked on 16 December 2026.

## Dependencies

The component-budget analysis in [Sections 2, 3 and 5 of the forest paper](https://github.com/LamKappa/research-results/blob/steiner-forests/paper/v2/results/steiner-forests/paper/paper.tex#L231) supplies the partition argument and height reduction. Its K1 guarantee is $\ln 4+\varepsilon$. The strict saving here requires the exchange and insertion arguments in Sections 6–8.

- **Proof.** [Section 5](paper.pdf#page=8) handles signed prices before [`ST.prices_to_columns`](formal/ST/LP.lean#L67) uses [`KSum.extend_columns`](https://github.com/LamKappa/research-results/blob/steiner-forests/paper/v2/results/steiner-forests/paper/formal/KSum/Truncation.lean#L120) to pass from bounded height to all columns.
- **Implementation.** The [reuse notice](NOTICE.txt) lists 41 unchanged files, including graph, partition and tape libraries. [`ST.Bare.machine`](formal/ST/Addendum/Binary.lean#L65) applies the [four-tape conversion `Works.turing`](https://github.com/LamKappa/research-results/blob/steiner-forests/paper/v2/results/steiner-forests/paper/formal/Steiner/Turing.lean#L476) to the algorithm that writes the returned edge list.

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

The [TeX source](paper.tex) is self-contained. Use pdfLaTeX with Latin Modern and the packages listed in the preamble. Compile in a clean directory until the references are stable. The resulting paper has 27 pages.

```sh
build=$(mktemp -d)
cp paper.tex "$build/"
(
  set -e
  cd "$build"
  export SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 TZ=UTC
  for pass in 1 2 3
  do
    pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error -recorder paper.tex
  done
)
printf '%s\n' "$build/paper.pdf"
```

## Citation, credit and corrections

*A 1.385-Approximation for Steiner Tree*. AI-generated research manuscript, version 3, 1 January 2027. [GitHub steiner-tree/approximation/v6](https://github.com/LamKappa/research-results/tree/steiner-tree/approximation/v6/results/steiner-tree/approximation). Specify Theorem 1.1 or Proposition 3.1 as appropriate.

OpenAI models working through Codex developed the argument, wrote the paper and code, and performed the checks. LamKappa serves solely as release maintainer. No human proof review is claimed. The work has not been peer reviewed.

Original text, figures and TeX source are under CC BY 4.0. Original code and configuration are under Apache-2.0. See [licenses](LICENSE.md) and [upstream credit](NOTICE.txt).

[Report a public error](https://github.com/LamKappa/research-results/issues) with the version, claim and first disputed step. For confidential concerns, use an established private channel to the maintainer. If none is available, request a private channel without posting sensitive details.

## Human review and AI use

**1 January 2027.** The algorithmic framework for the 1.385 guarantee has been reviewed and understood by the human contributor. No claim is made about understanding every detail of the partition LP argument.

The [verification record](verification.md) explains how the AI-assisted argument relates to the Lean proofs.
