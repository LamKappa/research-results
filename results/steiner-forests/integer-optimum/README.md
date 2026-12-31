# A Deterministic 1.6563-Approximation for Steiner Forest

**AI research candidate · steiner-forests/integer-optimum/v1 · 31 December 2026**

[Paper](paper.pdf) · [TeX](paper.tex) · [Model](model.md) · [Theorem A](formal/Candidate.lean#L15) · [Build](formal/README.md) · [Verification](verification.md) · [Proof guide](proof.md) · [Research path](research/route.md)

In prescribed-pair **Steiner Forest**, also known as the [minimum-cost requirement join](https://doi.org/10.1137/S0097539792236237) with unit requirements, the graph is a finite undirected multigraph with nonnegative rational edge costs. We must connect every listed pair. Pairs may share a tree, and a shared edge costs the same however many paths use it.

Our deterministic algorithm achieves **1.6563 against the integer optimum**. The cost-dependent LP and single-path sampling guarantees of the [preceding paper](https://github.com/LamKappa/research-results/tree/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation) remain separate.

## What the algorithm returns

**Theorem A.** The program rejects exactly the infeasible inputs. Otherwise it returns a forest $A$ of original edge indices connecting all pairs. For every feasible edge set $F$,

$$
10000 c(A) \le 16563 c(F).
$$

This includes cyclic competitors and gives cost zero at optimum zero. List indices distinguish parallel edges and repeated pairs. No partition of the demands is supplied. See [the precise statement](paper.tex#L141-L154), [the optimum formulation](formal/Candidate.lean#L30) and [the combined theorem](formal/Candidate.lean#L38).

## How the proof works

The algorithm can finish the forest now or buy some edges and solve the remaining problem. The difficulty is to estimate both choices against the **same** unknown completion.

* To finish, the algorithm tries temporary connections and replays the growth history to obtain actual edges. To bound the cost, the proof cuts selected links of a comparison tree early and reprices the pieces.
* To buy, it searches for real connections that jointly preserve the information needed to remove old edges. In the proof, one refund vector must work for every later choice of orders. The analysis tracks both endpoints of one demand per comparison tree even when other vertices have become representatives.
* A sequence of maximum-weight closures computes a common response. The [numerical certificate](numbers/README.md) pays for the error in this computation. The [decision inequality](paper.pdf#page=4) then gives a fixed recursion depth.

The [previous algorithm](https://github.com/LamKappa/research-results/tree/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation) achieved 1.67835 on the same integer objective. We retain parts of its growth, replay, search and program simulation. The stopping rule and the comparison of simultaneous purchases change. For the earlier LP, seed bound, expected cost or joint output of a forest and an LP, cite that version. This paper makes no new integrality-gap claim.

## Resource bounds

[Proposition 43](verification/theorems.md#proposition-43) and [the implementation theorem](formal/RP/SF165/App/Forest.lean#L11) concern the same answer as Theorem A. With $s$ the total number of edges and pairs, $B$ the [input size parameter](model.md#computational-model) and $L$ the encoded input length, the two charges on one arithmetic trace are bounded by $(s+2)^{k_1}$ and $(B+2)^{k_2}$. The five-stack program takes at most $\min((B+2)^k,(L+2)^k)$ bit steps including input and output. The programs and exponents are fixed before the instance. No random bits are needed. The large fixed tables and depth make this a theoretical result.

## Evidence and credit

The [statement map](verification/theorems.md) links the paper to the Lean sources. The [verification record](verification.md) describes the independent rebuild, formal scope, axiom checks and limits. [Section 1.2](paper.pdf#page=2) discusses related work. [Contributions](AI.md) identifies the direction and early constructions by Chang Xu and the algorithms, proofs and verification by AI systems. No human review of the full proof, peer review or priority is claimed.

## Building and citing the paper

In a clean directory containing [paper.tex](paper.tex) run the following with TeX Live 2026. The figures use TikZ in the source. The build uses pdfLaTeX with newpx, microtype, amsmath, amsthm, booktabs, caption, enumitem, fancyhdr, titlesec and hyperref.

~~~sh
export TZ=UTC LC_ALL=C SOURCE_DATE_EPOCH=1798675200 FORCE_SOURCE_DATE=1
for pass in 1 2 3
do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error paper.tex || exit 1
done
~~~

Expect 97 pages. See [reproduction](verification.md#reproduction) and the [file checksums](SHA256.json).

Cite *A Deterministic 1.6563-Approximation for Steiner Forest*, AI-generated research manuscript, version 1, 31 December 2026, `steiner-forests/integer-optimum/v1`. Chang Xu maintains the work through the LamKappa account. The [license and reuse notice](LICENSE.md) covers the CC BY 4.0 and Apache 2.0 materials. To [report an error](https://github.com/LamKappa/research-results/issues), identify the version, statement and first disputed step.
