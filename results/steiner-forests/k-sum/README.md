# A partition certificate for k-Sum-of-Steiner

**steiner-forests/k-sum · v4 · note · AI research candidate**

[Proof](proof.md) · [Model](model.md) · [Lean project](formal/README.md) · [Verification](verification.md) · [Live status](https://github.com/LamKappa/research-results/blob/main/results/steiner-forests/README.md) · [History](CHANGELOG.md)

The minimum q-Steiner forest problem and k-Sum-of-Steiner have the same optimum when $q=k$. In an undirected graph with nonnegative rational edge costs, cover all $n$ terminals at minimum total cost. The groups are free and there are no prescribed demand pairs. This note requires exactly $k$ components, each containing a terminal. Starting with at most $q$ trees, discard any without terminals. While fewer than $k$ remain, cut an edge on a path between two terminals in the same tree. Both sides contain a terminal and the cost cannot increase. The algorithm returns the purchased edges and a lower bound on the optimum.

**Web edition v4.** This update fixes formula display. The [proof](proof.md) retains its v2 identifier. The [Lean project from v3](formal/KSum.lean) covers K1’s output guarantee for a search variant and the gap bound K2. **This project does not cover the bit-time analysis.** The combined paper’s v2 Lean project proves [K1 with the full bit-time bound](https://github.com/LamKappa/research-results/blob/bcbbf0ba87a9de36fa03da0c368ec012781b7157/results/steiner-forests/paper/formal/Steiner.lean#L92).

**K1.** For every rational $0<\varepsilon\le1$, the deterministic algorithm detects infeasibility or returns a forest of cost $C$ and a feasible dual solution of value $D$ for the [capped partition LP](proof.md#1-statement). The support of the dual is a chain of at most $n-k$ partitions.

$$
D\le\mathrm{LP}_k\le\mathrm{OPT}\le C\le(\ln 4+\varepsilon)D.
$$

For the algorithm in the [note](proof.md#6-bit-complexity), the bit bound is $2^{2^{O(1/\varepsilon)}}\mathrm{poly}(L)$ for total input length $L$. The polynomial degree is independent of precision. The leading factor can be very large.

**K2.** On each fixed feasible instance, K1 gives $\mathrm{OPT}\le(\ln4)\mathrm{LP}_k$ by taking $\varepsilon$ to zero. The formal proof obtains this bound directly from a minimum-potential state. A matching lower bound and a zero-tolerance algorithm remain outside both arguments.

## Why the lower bound is available

At each price threshold, the old forest induces a partition. If the new piece touches $r$ parts, it displaces $\min\lbrace r-1,d\rbrace$ edges above the threshold, where $d$ is the number of parts still to merge. [Section 3](proof.md#3-replacing-edges-at-one-common-set-of-prices) integrates this count to get the refund. [Section 4](proof.md#4-finding-a-move-without-guessing-the-terminals) uses a grid and perfect hashing to search for replacements. At termination, [Section 5](proof.md#5-stopping-and-the-dual) removes one initial interval of the same chain to cover the search tolerance. The proof certifies the dual it produces. It gives no general separation algorithm for arbitrary dual inputs.

## Comparison and credit

[Ravi (1994), Theorem 1](https://doi.org/10.1016/0020-0190(94)00034-4) gives $2(1-1/(n-k+1))$ in this notation for at most $q=k$ trees. Ravi's bound tends to 2 as $n-k$ grows and can be smaller for small $n-k$. K1 gives a uniform bound and an instance-specific lower bound. This comparison was checked on 13 December 2026. No priority claim is made.

[Vygen’s lecture notes](https://www.or.uni-bonn.de/~vygen/files/tokyo.pdf#page=48) use the name minimum weight k-Steiner forest for this component-count model. Here $k$ counts trees, with no cluster capacity or quota of demand pairs.

The proof combines the restricted-component idea of Borchers and Du with harmonic witnesses and local search for ordinary Steiner tree. It adapts the partition formulation to a variable component count. See the [references and attribution](proof.md#references). The case $k=1$ includes ordinary Steiner tree. Prescribed demand pairs are outside the model.

## Citation and reports

Cite [*A partition certificate for k-Sum-of-Steiner* (2026), tag `steiner-forests/k-sum/v3`](https://github.com/LamKappa/research-results/tree/steiner-forests/k-sum/v3/results/steiner-forests/k-sum), claim K1 or K2. For the formal proof, also give the declaration name in the [claim map](formal/README.md). The [refund diagnostic](refund.py) is unchanged.

OpenAI Codex sessions developed the arguments, wrote the note and performed the checks. LamKappa maintains the release and claims no authorship. [AI disclosure](AI.md) · [Text and code licenses](LICENSE.md)

For public corrections, [open an issue](https://github.com/LamKappa/research-results/issues) with the tag, claim and first disputed step. Keep sensitive information out of public reports.

## Human review and AI use

**1 January 2027.** The human contributor has reviewed and understood the main algorithmic framework. Some technical proof details were developed using AI tools and verified in Lean. The contributor did not independently check those details line by line. [Lean coverage in the joint paper](../paper/verification.md).
