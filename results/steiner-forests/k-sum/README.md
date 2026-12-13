# A partition certificate for k-Sum-of-Steiner

**steiner-forests/k-sum · v1 · note · AI research candidate**

[Proof](proof.md) · [Model](model.md) · [Verification](verification.md) · [Live status](https://github.com/LamKappa/research-results/blob/main/results/steiner-forests/README.md) · [History](CHANGELOG.md)

Given an undirected graph with nonnegative rational costs, minimize the total cost of a forest with exactly $k$ trees that covers all $n$ terminals. Each tree must contain a terminal. The input specifies $k$ but leaves the groups free. The algorithm returns both the edges it buys and a lower bound on what any solution must pay.

**K1.** For every rational $0<\varepsilon\le1$, the deterministic algorithm detects infeasibility or returns a forest of cost $C$ and a feasible dual solution of value $D$ for the [capped partition LP](proof.md#1-statement). Its support is a chain of at most $n-k$ partitions.

$$
D\le\mathrm{LP}_k\le\mathrm{OPT}\le C\le(\ln 4+\varepsilon)D.
$$

The bit bound is $2^{2^{O(1/\varepsilon)}}\operatorname{poly}(L)$ for total input length $L$. The polynomial degree is independent of precision. The leading factor can be very large.

**K2.** On each fixed feasible instance, K1 gives $\mathrm{OPT}\le(\ln4)\mathrm{LP}_k$ by taking $\varepsilon$ to zero. This upper bound on the integrality gap provides neither a matching lower bound nor an algorithm with zero accuracy parameter.

## Why the lower bound is available

At each price threshold, the old forest induces a partition. If the new piece touches $r$ parts, it displaces $\min\{r-1,d\}$ edges above the threshold, where $d$ is the number of parts still to merge. [Section 3](proof.md#3-replacing-edges-at-one-common-set-of-prices) integrates this count to get the refund. [Section 4](proof.md#4-finding-a-move-without-guessing-the-terminals) uses a grid and perfect hashing to search for replacements. At termination, [Section 5](proof.md#5-stopping-and-the-dual) removes one initial interval of the same chain to cover the search tolerance. The proof certifies the dual it produces. It gives no general separation algorithm for arbitrary dual inputs.

## Comparison and credit

[Ravi (1994), Theorem 1](https://doi.org/10.1016/0020-0190(94)00034-4) gives $2(1-1/(n-k+1))$ in this notation for the minimum $q$-Steiner forest problem with at most $q=k$ trees. A solution with fewer than $k$ trees can be split without increasing cost. Ravi's bound tends to 2 as $n-k$ grows and can be smaller for small $n-k$. K1 gives a uniform bound and an instance-specific lower bound. This comparison was checked on 13 December 2026. No priority claim is made.

The proof combines the restricted-component idea of Borchers and Du with harmonic witnesses and local search for ordinary Steiner tree. It adapts the partition formulation to a variable component count. See the [references and attribution](proof.md#references). The case $k=1$ includes ordinary Steiner tree. Prescribed demand pairs are outside the model.

## Citation and reports

Cite [*A partition certificate for k-Sum-of-Steiner* (2026), tag `steiner-forests/k-sum/v1`](https://github.com/LamKappa/research-results/tree/steiner-forests/k-sum/v1/results/steiner-forests/k-sum), claim K1 or K2. The [refund diagnostic](refund.py) belongs to that version.

OpenAI Codex sessions developed the arguments, wrote the note and performed the checks. LamKappa maintains the release and claims no authorship. [AI disclosure](AI.md) · [Text and code licenses](LICENSE.md)

For public corrections, [open an issue](https://github.com/LamKappa/research-results/issues) with the tag, claim and first disputed step. Keep sensitive information out of public reports.
