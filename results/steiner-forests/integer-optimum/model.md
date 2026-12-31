# Prescribed-pair Steiner Forest

## Instance and objective

A finite undirected multigraph is given by a vertex count $n$, an ordered list of $m$ edges, and a list of $d_0$ required vertex pairs. Vertex identifiers start at zero. List positions distinguish edge indices and demand indices. Edge $e$ has cost $u_e/v_e$ with a nonnegative integer numerator and positive integer denominator, given in binary. The fraction need not be reduced. The graph may be disconnected. Loops, parallel edges, isolated vertices, repeated or reversed pairs, coincident endpoints, zero costs and empty lists are permitted.

Every listed pair must be connected. The cost of a set is the sum over its distinct original edge indices. The benchmark is the **integer optimum**, the minimum cost of any feasible edge set. Since costs are nonnegative, deleting cycle edges suffices to obtain a forest at no extra cost. A request whose endpoints are disconnected in the full graph makes the input infeasible.

There is no limit on the number of trees. The algorithm receives the entire instance before making a choice. It has no advice about a completion or a partition of the pairs. The algorithm may reuse real material already purchased. A demand link, a trial connection or a parity label by itself gives no free path for delivery.

## Output

The program must reject exactly the infeasible inputs. Otherwise it returns one forest of original edge indices serving every pair. Rejection and a successful empty answer are different. The bound compares the cost of this forest with the cost of **every** feasible edge set for the same instance. In particular the output must cost zero if there is a zero-cost solution.

## Computational model

Fix the deterministic program and its polynomial exponents before quantifying over instances. The input contains no random string or additional witness. The arithmetic and bit programs have the same output. Section 26 of the [manuscript](paper.pdf) gives the complete encoding, including list headers and the code for an empty answer.

Let $s=m+d_0$, $w(q)=\lceil\log_2\max(1,q)\rceil$ and $B=s+w(n)+\sum_e(w(u_e)+w(v_e))$. Let $L$ be the actual input length in bits. The program can process the identifiers in the two lists without enumerating all isolated vertices.

The arithmetic trace records rational operations and control steps. A record with input and output words $X,Y$ has charge $(|X|+|Y|+2)^8$. Word size is the sum of field sizes. The first account charges one for each rational field. The second charges $4+\lfloor\log_2\max(1,|a|)\rfloor+\lfloor\log_2 b\rfloor$ for a reduced field $a/b$ with $b>0$.

The bit program uses five binary stacks. It starts with the encoded input on one stack and four empty work stacks. It ends with its encoded answer and four empty work stacks. Bit time includes the individual stack and control steps and the input and output lengths. Only valid encodings are in scope.

[Version-specific bounds](README.md) give the guarantees for this model.
