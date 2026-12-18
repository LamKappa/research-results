# Scope of comparison

## Instance and objective

The graph is finite, undirected and given before any choice. Vertex identifiers are in $[0,n)$. The input lists $m$ edges, each with ordered endpoints for encoding and a nonnegative rational cost, and $d_0$ required vertex pairs. Positions in the two lists give permanent indices. Parallel edges, loops, isolated vertices, zero costs, repeated and reversed pairs, coincident endpoints and empty lists are allowed. All original pairs are mandatory. The cost is the sum over distinct chosen edge indices. There is no restriction on the number of trees and no station set.

An input is infeasible when a demand is disconnected in the full graph. Otherwise the benchmark is the cheapest feasible edge set. With nonnegative costs a cycle can be pruned. A purchase may change which pairs share a component. The algorithm can contract real prefix components for residual feasibility. A trial link, a row of the demand list or a cut label does not give free connectivity.

## Lower bounds and information

The ordinary cut relaxation assigns nonnegative capacities with at least one unit across every demand cut. The stronger LP uses the costs in choosing its rows, and allows a separate signed flow for each pair. At a branching node it constrains the same refund variables against all bought continuations. Its root variables and an ordinary-cut solution need not coincide on zero-cost edges. The proof compares the minima. There is no claimed improvement here for a fixed cost-independent polytope or for [Forest-BCR](https://arxiv.org/abs/2412.06518v1).

The public algorithm takes only the instance, plus a prescribed bit string in the sampling version. The comparison completion is chosen after the public list is fixed. For that completion the refund vector precedes the purchase subset. The sampler preserves each demand for every bit string. Its cost bound is a mean over all those strings, with the integer optimum as comparator.

## Resources

Let $s=m+d_0$, $N=2+3s$, $w(a)=\lceil\log_2\max(1,a)\rceil$ and $B$ be the sum of $w$ on the input cost numerators and positive denominators. The bit count is at most $m(261+8w(N))$. Rational operations and control are polynomial in $s$. Intermediate bit lengths and the five-stack bit time are polynomial in $s+w(n)+B$. The latter includes input and output. The LP has $O(N^2)$ rows and $O(N^4)$ constraint terms, with a separate $O(N^4(B+N))$ bit representation given the dimensions.

All polynomial exponents and programs are chosen before the instance. The guarantee is theoretical. The full branch has depth 789,263,126 with extremely large fixed search widths. The [paper](paper.pdf) supplies the detailed time model and [the evidence page](verification.md) states which parts have actually been run.
