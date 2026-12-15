# A partition certificate for k-Sum-of-Steiner

**AI research candidate · steiner-forests/k-sum/v2**  
[Statement and status](README.md) · [Verification](verification.md) · [References](#references)

The key observation is that the price of replacing part of a forest can be read off from one chain of partitions. We use this twice. A small collection of sampled thresholds lets us find a useful move without enumerating every terminal subset. At termination the same chain, with an initial interval removed, supplies a dual lower bound.

## 1. Statement

Let $G=(V,E)$ be a finite undirected graph with nonnegative rational costs given in binary. Let $T$ be a set of $n\ge 1$ terminals, and let $1\le k\le n$ be part of the input. Write $s=n-k$. A feasible forest spans $T$ and has exactly $k$ components, each containing a terminal. Singletons count. There are no prescribed pairs. For any set $K\subseteq T$ of at least two terminals in one connected component, let $c(K)$ be its minimum Steiner tree cost in $G$. Other terminals may be used.

For a partition $\mathcal P$ of $T$ put

$$
d_{\mathcal P}=(|\mathcal P|-k)_+,\qquad
r_{\mathcal P}(K)=|\lbrace P\in\mathcal P:P\cap K\ne\emptyset\rbrace|-1,\qquad
b_{\mathcal P}(K)=\min\lbrace d_{\mathcal P},r_{\mathcal P}(K)\rbrace.
$$

Use the following relaxation, with one column per such $K$ and one constraint per partition.

$$
\mathrm{LP}_k=\min\Big\lbrace \sum_K c(K)x_K:
x\ge0,\quad \sum_K b_{\mathcal P}(K)x_K\ge d_{\mathcal P}\quad\forall\mathcal P\Big\rbrace.
$$

The nonsingleton terminal sets of a feasible forest give a feasible integral vector. Identifying the parts hit by each such set leaves at most $k$ parts. Thus the sum of the uncapped ranks is at least $d_{\mathcal P}$, and capping each rank at that demand preserves the inequality.

**Claim K1.** For rational $0<\varepsilon\le1$ a deterministic algorithm either detects infeasibility or returns a forest of cost $C$ and a feasible dual vector $y$, supported on a chain of at most $s$ partitions, with

$$
D:=\sum_{\mathcal P}d_{\mathcal P}y_{\mathcal P}
\ \le\ \mathrm{LP}_k\ \le\ \mathrm{OPT}\ \le\ C\ \le\ (\ln 4+\varepsilon)D.
$$

The bit complexity is $2^{2^{O(1/\varepsilon)}}\mathrm{poly}(L)$ for total input length $L$. In particular the polynomial degree does not depend on the precision.

**Claim K2.** Letting $\varepsilon$ decrease to zero on each fixed feasible instance gives $\mathrm{OPT}\le(\ln 4)\mathrm{LP}_k$. This limit concerns the LP gap. K1 still has a positive accuracy parameter.

### Physical feasibility

An instance is feasible exactly when at most $k$ connected components of $G$ contain terminals. Whenever a purchased subgraph connects the terminals into at most $k$ groups, remove cycles and terminal-free components. If there are too few groups, delete an edge of a path between two terminals in one tree. Both sides contain a terminal. Repeat until there are $k$ groups, retaining isolated terminals throughout.

Consequently the optimum also equals the minimum, over partitions into $k$ nonempty clusters, of the sum of independently priced Steiner trees. In one direction take the union and apply the preceding operation. In the other direction use the forest components as clusters. Singletons cost zero. A cluster meeting different components of $G$ has infinite cost. The first conversion may change the partition. All subsequent constructions use shortest-path distances $\ell$ within connected components, retaining realizing paths. Expansion, taking the union and splitting never increase the charged cost. When $s=0$ return singletons and $y=0$. Below assume $s>0$ and feasibility.

## 2. Small trees and their witnesses

Set $h=\lceil 8/\varepsilon\rceil$, $p=2^h$ and $\delta=1/h$. A **piece** is a rooted full binary tree of height at most $h$ with distinct terminal labels on its leaves, at least two leaves, and a vertex of $G$ at each internal node. All positions lie in one connected component. Repeated positions are allowed. Price each edge by $\ell$ between its positions, counting copies separately.

**Cutting a tree.** For any allowable $K$, there exist pieces whose leaf sets connect $K$ with total price at most $(1+1/h)c(K)$. Here “connect” means that making each leaf set a clique connects all of $K$.

Start with an optimal tree, prune unlabeled tips, attach labels as leaves by zero-length edges as needed, and root and binarize using co-located copies. Suppress unary nodes by shortcutting. For a subtree $U$ let $R(U)$ be its largest root-to-leaf distance. The sum, over its internal nodes, of distances to their nearest descendant leaf is at most $c(U)-R(U)$, with $c(U)$ here denoting the sum of its edge lengths. Indeed, for the two branches let $a,b$ be their maximum lengths from the parent. The two induction bounds leave $a+b$ available. The parent needs at most $\min(a,b)$ and the reserved maximum is $\max(a,b)$.

Depth counts edges. Determine nearest descendants by tree-path length before any cuts, breaking ties by a fixed terminal order. Choose one residue modulo $h$ and cut at all positive-depth internal nodes in that residue. Each cut starts a lower piece. In the upper piece replace the cut subtree by a leaf labeled by its chosen descendant. Combine the extension with its incoming edge by shortcutting. The same selected label occurs in the lower piece, since the nearest-leaf rule is consistent along its path. Labels within one piece are distinct because the replaced subtrees are disjoint at its lower boundary. The pieces thus connect $K$, have height at most $h$, and over all $h$ residues the sum of the extra lengths is at most $c(K)$. Choose the cheapest residue. This is the restricted-component idea of Borchers and Du, with the bound proved here.

**Harmonic cost.** A witness edge joins two leaf labels and uses the path between them in its piece. Independently at every fork choose one child by a fair coin. A node's anchor is the leaf reached by following choices downward. At each fork join the anchors of its two children. These edges form a spanning tree of the labels by induction. Let $m_e$ be the number of witness paths using piece edge $e$, and $H_j=\sum_{i=1}^j1/i$, with $H_0=0$.

An edge ending at depth $d$ is used by its parent fork. To be used by at least $j$ more forks requires $j$ successive upward matches, of probability $2^{-j}$ for $0\le j<d$. Thus

$$
\mathbb E H_{m_e}=\sum_{j=0}^{d-1}\frac{2^{-j}}{j+1}
\le A_h:=\sum_{j=0}^{h-1}\frac{2^{-j}}{j+1}<2\ln2.
$$

Enumerating all choices therefore yields a witness tree of harmonic cost $\sum_e\ell_e H_{m_e}\le A_h c$ for every piece of price $c$. This is the harmonic witness analysis used for ordinary Steiner tree.

## 3. Replacing edges at one common set of prices

Maintain an abstract forest $S$ of $s$ witness edges on $T$. Witnesses have distinct identities, so repeated pairs are parallel edges. Every witness retains its original path. Preserve exactly those piece-edge copies still used by at least one witness. Different purchases use fresh copies even at identical positions. With $m_e$ now the current load, define

$$
B=\sum_{e:m_e>0}\ell_e,\qquad
\Phi=\sum_e\ell_e H_{m_e},\qquad
w_j=\sum_{e\text{ on the path of }j}\ell_e/m_e.
$$

The weights sum to $B$, since each live copy is shared equally among all its users. The physical solution costs at most $B\le\Phi$. Initialize by Kruskal on finite terminal distances, stopping after $s$ edges, each with a private path of load one. Doubling each optimal tree and shortcutting gives a terminal spanning tree per component of total cost at most $2\mathrm{OPT}$. Thus $\Phi_0\le2\mathrm{OPT}$. Return immediately with the zero dual if $B=0$.

For a piece with labels $K$, take its harmonic witness tree. If it has more than $s$ edges, keep any $s$ of them. Insert these new edges first, then scan the old edges in nondecreasing order of $w_j$, retaining an edge precisely when it preserves acyclicity and the size is still below $s$. The old forest alone has rank $s$, so this fills the quota. Let $R(K)$ be the weight of discarded old edges. Deleting $a$ users from a copy of load $m$ reduces its harmonic multiplier by at least $a/m$. Charging the new paths only for the witnesses retained, the actual potential decrease is at least

$$
R(K)-A_h c. \tag{1}
$$

To see why the refund depends only on $K$, let $\mathcal P_t$ be the partition into components of the old edges of weight at most $t$, including isolated terminals. Write $m(t)$ for their count of **edges**. Then $d_{\mathcal P_t}=s-m(t)$ and

$$
R(K)=\int_0^\infty b_{\mathcal P_t}(K)\,dt,\qquad
B=\int_0^\infty d_{\mathcal P_t}\,dt. \tag{2}
$$

Indeed, when the new tree fits without truncation, the scan through threshold $t$ selects $\min\lbrace s,m(t)+r_{\mathcal P_t}(K)\rbrace$ edges in total. Contracting the light old edges shows the rank formula, since the new tree connects exactly the parts it touches. Subtract the number of heavy edges still needed from $s-m(t)$ to count discarded edges heavier than $t$. This gives $b_{\mathcal P_t}(K)$. In the truncated case all old edges are discarded and $r_{\mathcal P_t}(K)\ge |K|-1-m(t)\ge s-m(t)$, giving the same formula. Integrating these counts proves (2).

The cap in the LP is precisely the maximum number of heavy edges available for a refund.

## 4. Finding a move without guessing the terminals

The following search, also allowing a null move, returns a nonnegative decrease $g$ such that **for every** eligible piece of price $c$ and labels $K$,

$$
g\ge(1-\delta)R(K)-A_h c. \tag{3}
$$

Only the refund is approximated. A multiplicative approximation to the net decrease is unnecessary.

**Sampling.** Enumerate $W$ among the distinct positive old weights. Put $M=ph$ and $t_i=iW/M$ for $1\le i\le M$. For any $K$ the right sum $(W/M)\sum_i b_{\mathcal P_{t_i}}(K)$ underestimates the integral. If $R(K)>0$, use the guess equal to the largest discarded weight. At most $p$ weights are discarded, each losing at most $W/M$ in the right sum, even at grid points. The loss is at most $\delta R(K)$. Zero refund already satisfies (3) by the null move.

**Colors.** Give a terminal $u$ the objects $(0,u)$ and $(i,\mathcal P_{t_i}(u))$ for $1\le i\le M$, where the latter records its part. The universe has size $U\le n(M+1)$ and a target piece touches at most $a=p(M+1)$ distinct objects. Use a family of maps to $a^2$ colors such that one map separates any particular set of at most $a$ objects.

For completeness, number the universe starting at zero. Use the identity if $U\le a^2$. Otherwise take a prime $U\le P<2U$ by Bertrand's postulate, found by trial division, and enumerate $x\mapsto ((ux+v)\bmod P)\bmod a^2$ for $1\le u<P$ and $0\le v<P$. A pair of distinct inputs has uniform distinct images before the last reduction. Its collision probability is at most $(\lceil P/a^2\rceil-1)/(P-1)\le1/a^2$. The union bound proves the assertion.

**Optimization.** For every guess of $W$, map and ordered full binary shape with at least two leaves and height at most $h$, enumerate all leaf-by-layer color tables with distinct colors at layer zero. For layer $i>0$ count the different colors, subtract one, and cap at $d_{\mathcal P_{t_i}}$. This never overestimates the true capped count of a matching assignment. Two terminals in the same part must have the same color there. For a target piece there is a map and table giving equality at every layer.

Find the least price of any matching assignment. At a leaf $v$ set $D_v(x)=0$ for a terminal $x$ matching its whole color column, and infinity otherwise. At an internal node set

$$
D_v(x)=\sum_{u\text{ child of }v}\min_{y:\ell(x,y)<\infty}
\big(D_u(y)+\ell(x,y)\big).
$$

Minimize over the root and backtrack whenever finite. Layer zero enforces distinct terminals. On the returned piece enumerate the anchor choices as in Section 2, apply the scan of Section 3 and evaluate the true decrease. Take the best move found. For the table separating the target objects, the returned price is no larger than the target price, and its true refund is at least the target's sampled refund. This proves (3).

## 5. Stopping and the dual

If $g>\tau:=\delta B/s$, execute a maximizing move. Otherwise stop. Break ties by a fixed order throughout. Since $\Phi\ge B\ge\mathrm{OPT}$ and $\Phi_0-\Phi\le\mathrm{OPT}$, there are at most $s/\delta$ accepted moves when $\mathrm{OPT}>0$. If the optimum is zero, initialization already has zero cost.

At termination put $\mu=\tau/(1-\delta)$. For any piece as above,

$$
(1-\delta)\int_\mu^\infty b_{\mathcal P_t}(K)\,dt\le A_h c. \tag{4}
$$

When the integral vanishes this follows from nonnegativity. Otherwise the integrand, a nonincreasing integer count, is at least one throughout $[0,\mu)$. Removing that interval absorbs $\tau$ in (3).

Every allowable column $K$, even a large one, admits the decomposition of Section 2. Its pieces with labels $K_i$ satisfy $r_{\mathcal P}(K)\le\sum_i r_{\mathcal P}(K_i)$ for every partition, because they connect $K$. The inequality persists under the common cap. Summing (4) gives the dual constraint $\sum_{\mathcal P}b_{\mathcal P}(K)y_{\mathcal P}\le c(K)$ for

$$
y_{\mathcal P}=\frac{1-\delta}{A_h(1+\delta)}
\mathrm{length}\lbrace t\ge\mu:\mathcal P_t=\mathcal P\rbrace
\quad(d_{\mathcal P}>0).
$$

Assign zero elsewhere. There are at most $s$ positive-length intervals of positive demand. The partition chain and its rational lengths are read directly from the sorted weights. By (2),

$$
D\ge \frac{(1-\delta)(B-s\mu)}{A_h(1+\delta)}
=\frac{(1-2\delta)B}{A_h(1+\delta)}.
$$

Therefore $C\le B\le A_h(1+\delta)D/(1-2\delta)$. Since $h-2\ge6/\varepsilon$, the factor is less than $\ln4+3\ln4/(h-2)\le\ln4+\varepsilon$. This proves K1 by weak duality. The proof establishes feasibility of the particular dual produced here. It does not supply a general separation oracle for arbitrary dual vectors.

## 6. Bit complexity

There are $2^{O(p)}$ ordered shapes and anchor patterns, at most $2^{O(a\log a)}$ tables per shape, and polynomially many choices of weight and hash in $L,p,h$. Each positional dynamic program takes $O(p|V|^2)$ elementary additions and comparisons. Since $a=p(ph+1)$, the claimed bound follows, including all search iterations.

Multiply the input costs by the product of their denominators. Finite shortest paths may be simple. Loads never exceed $h$, so $h!$ clears all harmonic and cost-share denominators after this scaling. Recompute shares from the live paths at each step. There are at most $s$ live purchases, each with $O(p)$ edges. The grid, cutoff and rational dual use integers of bit length polynomial in $L,p,h$. Undo the original scaling in both the output cost and the dual. No comparison with an irrational number is needed.

## References

- [Ravi, Theorem 1 (1994)](https://doi.org/10.1016/0020-0190(94)00034-4) gives a primal-dual approximation for the component-count problem.
- [Borchers and Du (1997)](https://epubs.siam.org/doi/abs/10.1137/S0097539795281086) analyze the cost of restricting the number of terminals per component.
- For ordinary Steiner tree, see [Byrka, Grandoni, Rothvoss and Sanità](https://doi.org/10.1145/2432622.2432628), [Goemans, Olver, Rothvoss and Zenklusen](https://arxiv.org/abs/1111.7280) and [Traub and Zenklusen, Section 3](https://arxiv.org/abs/2107.07403). The local search here uses harmonic witnesses with an explicit forest rank quota.
- [Chakrabarty, Könemann and Pritchard](https://arxiv.org/abs/0910.0281) discuss the partition formulation for the one-component case. The residual-demand cap matters when $k$ varies.
- For perfect hash families see [Naor, Schulman and Srinivasan](https://users.cms.caltech.edu/~schulman/Papers/splitters.pdf). Section 4 uses an elementary construction.
