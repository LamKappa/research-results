# Steiner tree in an undirected graph

The input consists of the number $n$ of vertices of a finite undirected graph, a list of edges and a list of terminals. Vertices are numbered from $0$ to $n-1$. Each edge record $(u,v,a,b)$ gives its endpoints and its cost $a/b$, where $a$ is a nonnegative integer and $b$ is a positive integer. Fractions need not be reduced. The position of an edge in the list, starting at zero, is its identifier. Loops, parallel edges, isolated vertices and disconnected graphs are allowed. Repeated terminal entries denote the same vertex.

A feasible tree is a connected acyclic subgraph containing all terminals. It may include other vertices. Its cost is the sum of its edge costs, counting each edge once. With no terminals the required tree is empty. With one distinct terminal it consists of that vertex alone. Both cases are feasible with cost zero. Write $\mathrm{OPT}$ for the minimum cost on a feasible input.

Can a single deterministic algorithm meet the following requirements for some absolute constant $\delta>0$?

- On every infeasible input it reports infeasibility.
- On every feasible input it returns the distinct input edge identifiers of a feasible tree of cost at most $(\ln 4-\delta)\mathrm{OPT}$. In particular, a zero optimum requires a zero-cost tree.

Integers are encoded in binary with unambiguous field and list boundaries. The worst-case running time on a deterministic multitape Turing machine must be polynomial in the total input bit length. This includes reading the input, performing arithmetic and writing the output. The polynomial and $\delta$ must be independent of the instance.
