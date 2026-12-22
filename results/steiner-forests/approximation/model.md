# Scope of comparison

## Instance and objective

The graph is finite, undirected and given before any choice. Vertex identifiers are in $[0,n)$. The input lists $m$ edges, each with ordered endpoints for encoding and a nonnegative rational cost, and $d_0$ required vertex pairs. Positions in the two lists give permanent indices. Parallel edges, loops, isolated vertices, zero costs, repeated and reversed pairs, coincident endpoints and empty lists are allowed. All original pairs are mandatory. The cost is the sum over distinct chosen edge indices. There is no restriction on the number of trees and no station set.

An input is infeasible when a demand is disconnected in the full graph. Otherwise the benchmark is the cheapest feasible edge set. With nonnegative costs a cycle can be pruned. A purchase may change which pairs share a component. The algorithm can contract real prefix components for residual feasibility. A trial link, a row of the demand list or a cut label does not give free connectivity.

## Lower bounds and information

The ordinary cut relaxation assigns nonnegative capacities with at least one unit across every demand cut. The stronger LP uses the costs in choosing its rows, and allows a separate signed flow for each pair. At a branching node it constrains the same refund variables against all bought continuations. Its root variables and an ordinary-cut solution need not coincide on zero-cost edges. The proof compares the minima. There is no claimed improvement here for a fixed cost-independent polytope or for [Forest-BCR](https://arxiv.org/abs/2412.06518v1).

The public algorithm takes only the instance, plus a prescribed bit string in the sampling version. The comparison completion is chosen after the public list is fixed. For that completion the refund vector precedes the purchase subset. The sampler preserves each demand for every bit string. Its cost bound is a mean over all those strings, with the integer optimum as comparator.

## Computational model

Let $s=m+d_0$, $N=2+3s$ and $w(a)=\lceil\log_2\max(1,a)\rceil$. Each cost is supplied as a binary numerator $u_e\ge 0$ and a positive binary denominator $v_e$. Set $B=\sum_e(w(u_e)+w(v_e))$. The input gives $n$ and the two indexed lists. It need not enumerate unused vertices.

The programs and polynomial exponents are fixed before the instance is given. One run on the graph and requests produces the deterministic answer, the cost-dependent LP and the required seed length. A second program takes the same input and a bit string of that length and produces one sample. A separate writer outputs the LP as a bit stream that is self-delimiting given $m$ and $d_0$. The algorithms do not need an LP optimizer.

For each of the two rational programs, the arithmetic and binary accounts use the same execution trace, including control operations. A record with input and output words $X$ and $Y$ has simulation charge $(|X|+|Y|+2)^8$. Word size sums field sizes. The arithmetic account assigns one unit to each rational field. The binary account assigns a reduced field $a/b$, with $b>0$, size $4+\lfloor\log_2\max(1,|a|)\rfloor+\lfloor\log_2 b\rfloor$.

Arithmetic and control costs are measured in terms of $s$. Intermediate bit lengths and bit time use $s+w(n)+B$. The bit machine uses five binary stacks. Bit time counts elementary stack and control steps and includes the input and output lengths.

[Version-specific bounds](README.md) give the resource guarantees for the programs in this edition.
