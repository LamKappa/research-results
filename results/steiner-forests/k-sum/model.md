# Scope of comparison

The entire finite undirected graph is given explicitly, with nonnegative rational edge costs in binary. The input also gives a nonempty terminal subset $T$ and an integer $1\le k\le |T|$. Vertices outside $T$ may be used as Steiner points. Zero costs, disconnected graphs and isolated terminals are allowed.

A solution contains every terminal and exactly $k$ trees, each containing a terminal. A singleton counts as one tree. Unused nonterminals may be omitted. Minimize the sum of the costs of the distinct purchased edges. There are no prescribed pairs, roots, capacities or group sizes.

Equivalently, optimize over all partitions into $k$ nonempty terminal sets and charge a minimum Steiner tree separately for each set. Such a tree may pass through other terminals. The two optima agree because the union can be split back into exactly $k$ trees without increasing its cost. This operation may change the partition.

The algorithm must detect infeasibility or construct a physical forest and a dual lower bound for the capped partition relaxation in [Section 1](proof.md#1-statement). The comparison is to the minimum physical cost. Complexity counts deterministic bit operations on the graph, terminal list, count and rational precision input. The [result page](README.md) gives the guarantees for this version.
