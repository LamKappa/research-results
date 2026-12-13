# Scope of comparison

## F1 · Facility choice and shared edges

The input gives a finite undirected graph, a client set $J$, a set $W$ of possible facilities, an integer budget $k\ge0$ and nonnegative edge and opening costs. The graph and sets are explicit. Costs are rational numbers encoded in binary. The sets may overlap. The graph may be disconnected.

Choose $O\subseteq W$ with $|O|\le k$ and buy edges connecting each client to at least one member of $O$. A client at an open site is already served. Closed sites may be intermediate vertices. Minimize the cost of the edge union plus the sum of opening costs over distinct open sites.

The benchmark splits a single optimum into its edge and opening costs. All decisions use the full input. The algorithm must detect infeasibility or produce the actual network and sites. The [result page](README.md) states the deterministic guarantee and the role of precision in the bit complexity.

There are no separate assignment distances, capacities, prescribed client pairs or further restrictions on which sites may open together.

## F2 · Tree exchange

Two spanning trees have disjoint edge identities on the same vertices. Parallel copies are allowed. They have equal red counts and every red edge meets a designated root. Blue edges may meet it too. The second tree is partitioned into nonempty connected edge blocks with at most one red edge per block. The bound uses the largest permitted block size. Each exchange is tested against the original first tree. Feasibility of arbitrary simultaneous exchanges is outside the claim.
