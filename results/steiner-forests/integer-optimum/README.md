# A Cost-Dependent LP Bound for the 1.6563-Approximation to Steiner Forest

**AI research candidate · steiner-forests/integer-optimum/v3 · Manuscript 2.4 · 1 January 2027**

[Paper 2.4 (PDF)](paper.pdf) · [TeX](paper.tex) · [Model](model.md) · [Joint theorem in Lean](formal/RP/SF165LP/Result.lean#L44-L57) · [Build](formal/README.md) · [Verification](verification.md) · [Proof guide](proof.md) · [Research path](research/route.md)

In prescribed-pair **Steiner Forest**, the input is an undirected graph with nonnegative rational edge costs and a list of demands. We must connect every pair at minimum total cost. Paths may share edges, which we pay for only once. This is the [minimum-cost requirement join](https://doi.org/10.1137/S0097539792236237) with a unit connectivity requirement for each prescribed pair.

[Version 1](https://github.com/LamKappa/research-results/tree/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum) gave a deterministic 1.6563 guarantee against the integer optimum. [Version 2](https://github.com/LamKappa/research-results/blob/0cc504a7d45b89c26b3a8f46c750895274fa22e1/results/steiner-forests/integer-optimum/paper.pdf) extended the analysis to a linear relaxation. The algorithm returns the **same forest** and also constructs a sparse, cost-dependent linear program. The same coefficient holds against this lower bound. The algorithm needs neither an optimal grouping of the demands nor a solution of the LP.

Manuscript 2.4 revises the presentation. [Theorem 1.1](paper.pdf#page=4) now states that both LPs have rational minimizers. The [worked example](paper.pdf#page=5) explains why deleting several edges at once requires a joint test. The [proof outline](paper.pdf#page=7) links the comparison at a single call to the full argument. The algorithm, approximation factor and formal proofs are unchanged.

## Theorem 1.1

One fixed polynomial-time program writes the two outputs. If a demand is impossible, it reports infeasibility and writes an infeasible LP. Otherwise the program returns a forest $H$ of original edge indices serving every demand and a relaxation with value $\mathrm{LP}$ satisfying

$$
L_{\mathrm{cut}} \le \mathrm{LP} \le \mathrm{OPT} \le c(H) \le 1.6563 \mathrm{LP}.
$$

The last inequality holds with the objective of **any real feasible point** in place of the LP minimum, for the very same $H$. The ordinary cut bound and the new minimum have rational minimizers. If the optimum is zero, the forest costs zero. A binary vector of original edges admits a lift exactly when those edges connect all the demands, even if the vector includes redundant edges.

See [the statement](paper.tex#L174-L197), [the exact projection](formal/RP/SF165LP/Result.lean#L35-L41), [the two minima](formal/RP/SF165LP/Result.lean#L25-L33) and [the real-point guarantee](formal/RP/SF165LP/Quality.lean#L14-L37). Neither the ordinary undirected cut bound alone nor Forest-BCR is the benchmark for the factor 1.6563.

## What strengthens the comparison

A single growth history gives the algorithm a way to finish immediately and several possible purchases. The LP records the mean charge of the trials **before** choosing the cheapest actual completion. At each call all children must use the same vector of savings. They may discard different edges. The [single-call comparison](paper.pdf#page=12) proves that every feasible integral edge set can meet these constraints. The converse argument uses only the resulting inequalities on the budgets.

The [auxiliary scope note](proof.md#scope-of-the-physical-comparison) specifies the rate and distance conditions used in the physical comparison in both editions. It explains the connection to Proposition 21 and Lemma 22 of version 1.

## Resources and earlier results

Write $m$ for the number of edges, $d_0$ for the number of demands and $s=m+d_0$. The number of variables, rows and nonzero variable terms, including the objective, is $O((s+1)^2)$ in total. The [fixed computational model](model.md) specifies the input and the forest answer. [Appendix F](paper.pdf#page=104) gives the encoding and [Section F.6](paper.pdf#page=109) describes the additional output.

- The [forest program](formal/RP/SF165/App/Forest.lean#L11) retains its two cost bounds. The [joint program](formal/RP/SF165LP/Print.lean#L25-L34) has both bounds on the same arithmetic trace for its pair of outputs. One bound is polynomial in $s+2$, the other in $B+2$ for the input size parameter $B$ of the model.
- The [bit implementation](formal/RP/SF165LP/Termination.lean#L59) runs on five binary stacks. For a fixed $k$ its time, including reading and writing, is at most $\min((B+2)^k,(L+2)^k)$ with binary input length $L$. A [separate printer](formal/RP/SF165LP/Result.lean#L60-L67) writes a matrix uniquely decodable given the edge and demand counts. The bounds are theoretical. The fixed search limits and recursion depth are very large.

For the [earlier 1.67835 result](https://github.com/LamKappa/research-results/tree/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation) the deterministic LP comparison, single-path sampler and program returning the bit count have their own statements. We use parts of its growth, search, rounding and computation proofs. We give no dominance relation between the two cost-dependent LPs or improved guarantee for that sampler. The [comparison by claim](proof.md#earlier-results-and-what-carries-over) explains what each version supplies. This result concerns prescribed pairs with unrestricted component count. It leaves component budgets, facility budgets and restrictions on exchange size separate.

## Reading, building and citing

Start with the [45 statements](verification/theorems.md), [twenty independent checks](verification/contracts.md) and [replay scope](verification.md). The base and the extension were checked in stages. No practical solver performance or human proof certification is claimed. See [contributions](AI.md) and [rights and reuse](LICENSE.md).

In an empty directory with only `paper.tex`, use pdfLaTeX with TeX Live 2026. The figures and bibliography are in the source.

~~~sh
export TZ=UTC LC_ALL=C SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1
for pass in 1 2 3 4
do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error paper.tex || exit 1
done
~~~

Expect 114 pages. Passes three and four produced the same PDF. See the [release checksums](SHA256.json) and [evidence](verification.md) for the tested files and build environment.

Cite *A Cost-Dependent LP Bound for the 1.6563-Approximation to Steiner Forest*, AI-generated research manuscript, version 2.4, 1 January 2027, `steiner-forests/integer-optimum/v3`, Theorem 1.1. Chang Xu maintains this release through the LamKappa account. [Report an error](https://github.com/LamKappa/research-results/issues) with the version, statement and first disputed step.

## Human review and AI use

**1 January 2027.** The human contributor has reviewed the Steiner Forest algorithm and understands the main ideas of the LP comparison, without claiming to understand all the technical details.

AI systems developed the technical proofs. See the [scope of formal verification](verification.md).
