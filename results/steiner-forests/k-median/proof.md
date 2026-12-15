# Balanced tree exchanges for k-median Steiner forest

**AI research candidate · steiner-forests/k-median/v2**  
[Statement and status](README.md) · [Verification](verification.md) · [References](#references)

A virtual root converts facility choice into a count of marked edges. An ordinary spanning-tree exchange can change this count. We show that small connected blocks can be grouped into bounded-size exchanges preserving the count exactly. This lets a harmonic local search charge each facility opening once in the comparison.

## 1. Statement and representation

**Claim F1.** In a finite undirected graph with nonnegative binary rational edge costs, let $J,W\subseteq V$ be the clients and admissible facilities, respectively, with nonnegative binary rational opening costs $\phi_f$. The sets may overlap. Given an integer $k\ge0$, open at most $k$ facilities and buy a subgraph connecting every client to some open facility. Both vertices and edges may be shared. There are no assignment costs, capacities or restrictions on using closed sites as intermediate vertices.

For each fixed rational $0<\varepsilon\le1$ a deterministic polynomial-bit-time algorithm detects infeasibility or outputs a physical network $F$ and open set $O$ with

$$
|O|\le k,\qquad c(F)+\phi(O)\le(\ln4+\varepsilon)C^\ast+F^\ast.
$$

Here $C^\ast,F^\ast$ are the edge and opening costs of the **same** optimum. The inequality bounds the sum. It gives no separate upper bound on $\phi(O)$.

Assume $n=|J|>0$ and $k\ge1$, since no clients require no purchases and a zero budget with clients is infeasible. Each graph component containing clients must contain a possible facility, and the number of these components must be at most $k$. These tests suffice. Work with finite shortest-path distances $\ell$ in each component, retaining their paths.

Remove cycles and unused components from an optimum and keep one open facility in each tree with clients. Prune leaves other than clients and retained facilities. These changes cannot increase either cost, so by optimality neither cost changes. Guess the number $q$ of remaining facilities by trying $1\le q\le\min(k,n,|W|)$.

In a branch maintain a tree on $J\cup\lbrace o\rbrace$ with a virtual root $o$. Edges incident to $o$ are red and each names one facility. Its physical meaning is a path from that facility to the client at the other end. A blue edge represents a client-to-client path. There are exactly $q$ red edges. Open the named facilities, take the union of the paths and delete cycles. The first red edge on each root path certifies service. Coincident names need only one opening.

## 2. A balanced exchange lemma

**Claim F2.** Let $X,Y$ be trees spanning the same vertices, with disjoint edge identities, allowing parallel copies. Each has $b$ red edges, all incident to $o$. Blue edges may also meet $o$. Partition the edges of $Y$ into nonempty connected blocks, each of at most $p$ edges and containing at most one red edge. There are partitions of $Y$ into unions $I_j$ of at most $p+1$ blocks and of $X$ into sets $D_j$ such that

$$
|I_j|=|D_j|,\qquad r(I_j)=r(D_j),\qquad X-D_j+I_j\text{ is a tree},
$$

where $r$ counts red edges. Each exchange is relative to the original $X$. The assertion does not require arbitrary subfamilies to be feasible together.

### A test for a two-way exchange

Orient both trees away from $o$. Let $N_X,N_Y$ be their incidence matrices with the root row removed, positive at the head. Both are invertible by leaf elimination. Work over the rationals and set $M=N_X^{-1}N_Y$. In the columns indexed by a block union $I$, multiply just the red rows of $M$ by an indeterminate $t$. Denote the resulting matrix by $M_t$ and put $f_I(t)=\det(M_t)/\det(M)$.

If the coefficient of $t^{r(I)}$ is nonzero, expansion along columns $I$ gives a row set $D$ of size $|I|$ with $r(D)=r(I)$ and two nonzero complementary minors of $M$. Indeed, the term for $D$ is multiplied by $t^{r(D)}$. In the $X$ coordinates the old columns are the identity. The two minors therefore certify both $X-D+I$ and $Y-I+D$ as trees, since edge sets of the correct size with nonsingular reduced incidence matrix are spanning trees.

Write the old red edges as $ox_1,\ldots,ox_b$. Label a vertex $v$ by $a(v)=i$ if the $X$ path from $o$ starts with $ox_i$, and by zero otherwise, including $a(o)=0$. Put $e_0=0$, with $e_i$ the other unit vectors. Then

$$
 f_I(t)=\det(\mathrm{Id}_b+(t-1)P_I),\qquad
 (P_I)_{\cdot i}=\sum_{uv\in I\cap Y[o,x_i]}(e_{a(v)}-e_{a(u)}).
$$

In fact, in $M_tM^{-1}$ all unmodified rows are identity rows. The red entries of the $M$ column for $uv$ describe the signed $X$ path from $u$ to $v$. The $M^{-1}$ column for $ox_i$ describes the directed $Y$ path to $x_i$. Restricting to red rows and columns gives the formula.

### Choosing the group

A top block contains $o$. Its branch consists of the nonroot vertices whose path in $Y$ starts with an edge of that block. These branches partition the nonroot vertices. A red block is necessarily a top block. For each block its vertex nearest $o$ is unique, by connectedness.

Choose a block $C$ whose nearest vertex $u$ is as deep as possible. Every vertex of $U=V(C)\setminus\lbrace u\rbrace$ has no incident edge of $Y$ outside $C$, since such an edge would start a deeper block. If all blocks are top blocks, prefer a blue block when one exists. If all are red, choose a block containing a nonroot endpoint $x_i$ of an old red edge. The case of no edges is vacuous.

Let

$$
 S=\lbrace i:x_i\in U\rbrace,\qquad R=S\setminus\lbrace a(u)\rbrace,\qquad m=|R|.
$$

We have $m\ge r(C)$. A nontop block has no red edge, and if a red top block was chosen then $u=o$ and $S$ is nonempty. When $b=0$ simply take $I=C$, since $f_I=1$.

Apart from $C$ there are $b-r(C)$ red top blocks. At most $b-m$ of their branches contain some $x_i$ with $i\notin R$. Choose $m-r(C)$ red top blocks whose branches contain no such endpoint, and let $H$ be their edge union. Set $I=C\cup H$. Then $r(I)=m$ and at most $1+m\le1+p$ blocks are used.

For $i\notin S$ the path to $x_i$ misses $C$ by the leaf property and misses $H$ because $i\notin R$. Only columns in $S$ of $P_I$ can be nonzero. On those columns $C$ contributes $e_i-e_{a(u)}$ by telescoping. Thus we need only the principal block on $S$.

- If $a(u)\in S$, its endpoint was excluded from $R$, so $H$ avoids the entire branch of $C$. The principal block is $\mathrm{Id}-e_{a(u)}\mathbf1^\top$ in coordinates indexed by $S$. It is a projection of rank $|S|-1$. Hence $f_I(t)=t^{|S|-1}=t^m$.
- If $a(u)\notin S$, the contribution of $C$ on the principal block is the identity. The paths to the endpoints in $S$ all receive the same contribution from $H$. It is zero unless a selected top block is above $C$, in which case all the paths leave it at the same vertex $w$ on the way to $u$. The contribution is then $e_{a(w)}$ restricted to $S$. Thus the principal block is $\mathrm{Id}+v\mathbf1^\top$ for zero or a unit vector $v$. Its determinant is $1$ or $2$, so the coefficient of $t^{|S|}=t^m$ is nonzero. The empty principal block has determinant one.

This proves the two-way exchange test for the chosen group.

### Recursion

Obtain $D$ from the test and contract $D$ in both $X$ and $Y-I+D$. The remaining edges $X-D$ and $Y-I$ form trees with equal red counts. Red edges still meet the image of $o$, and blue edges newly incident to it are allowed. A remaining connected block stays connected and loses no edge, since the contracted tree has no loops. Recurse on the smaller instance. Lifting a later individual exchange reinstates all previously contracted old edges and yields a tree relative to the original $X$. The deleted old sets and inserted groups each partition their respective tree. This proves F2.

## 3. The comparison tree

Set $h=\lceil8/\varepsilon\rceil$ and $p=2^h$. Ordinary pieces are the binary client trees of height at most $h$ in [the companion note, Section 2](https://github.com/LamKappa/research-results/blob/steiner-forests/k-sum/v1/results/steiner-forests/k-sum/proof.md#2-small-trees-and-their-witnesses). For a facility piece add a new root at a site $f\in W$ in the same graph component as the client tree, with a zero-length left edge to a separate facility leaf at $f$ and a right edge to the client tree root. In this case the client tree may be one leaf. A site and a client sharing a position still have distinct labels.

At each fork join the two child anchors as in the companion note. Only the top fork can create a facility witness. Rename its facility endpoint $o$ and mark the edge red with name $f$. Each piece gives a connected block with at most $p$ edges and at most one red edge. With harmonic numbers $H_j$ and path loads $m_e$, fair downward anchors give expected harmonic cost $\sum_e\ell_e H_{m_e}$ at most $\ln4$ times the piece price, including the stem. The extra level changes only the finite truncation of the geometric sum. Enumerate the choices to obtain this bound deterministically.

Root each normalized optimal tree at its site. Retain the stem from the site to the first client or branching point, possibly of length zero. Attach co-located client leaves and binarize the customer subtree as in the companion note. Apply its depth-residue cuts to that subtree only. The top piece keeps the stem and the unique facility leaf. A single client needs only its stem. The total price is at most $(1+1/h)C^\ast$. Every cut duplicates one label and creates one more piece. Hence a tree with $j$ clients contributes exactly $j$ witnesses including its red one. They connect the clients to $o$ by the shared labels. Over all trees the $n$ witnesses form a spanning tree $Y$ with exactly $q$ red edges. Its total insertion potential, including opening charges, is at most

$$
(\ln4)(1+1/h)C^\ast+F^\ast. \tag{5}
$$

## 4. Initialization, search and cost

**Initialization.** Make all finite client-distance edges blue and for every finite site-client distance add a red copy from $o$ to the client at cost $\ell(f,j)+\phi_f$. Find a least-cost tree with exactly $q$ red edges, skipping infeasible branches. For the correct guess a doubled walk from each optimal facility, shortcut to clients in order of first visit, gives one red edge followed by blue edges. It costs at most $2C^\ast+F^\ast$ over all components.

Here is a direct polynomial algorithm for the specified count. Add the same parameter $\lambda$ to every red weight. Sweep from below to above all red-blue crossing values. At ties move from red-first to blue-first by adjacent swaps within each tied group, keeping same-color orders fixed. Run Kruskal at each intermediate order. All these orders give minimum trees for the modified weights. A swap changes the red count by at most one, since the partition after the swapped pair is the same in either order. The extreme orders attain the maximum and minimum possible red counts by the greedy rank rule. The sweep visits every feasible count, and the common term $\lambda q$ cancels among trees of that count. There are at most as many swaps as red-blue pairs. With no crossings, a single order suffices.

**State.** Each purchased piece has a separate copy of each tree edge, shared by exactly the live witnesses using it. Distinct copies stay separate even when their shortest paths overlap. Drop copies of load zero. Let $B$ be the sum of lengths of the remaining copies, $A$ the sum of site charges over live red witnesses with multiplicity, and

$$
\Phi=A+\sum_e\ell_e H_{m_e},\qquad
w_j=\sum_{e\text{ used by }j}\frac{\ell_e}{m_e}
+\begin{cases}\phi_f & j\text{ is red with name }f,\\ 0 & \text{otherwise.}\end{cases}
$$

Then $\sum_jw_j=B+A\le\Phi$. The initial paths each have load one. If a red witness disappears, its charge disappears too. A remaining blue path can still use that site as an intermediate vertex. At decoding, repeated sites and overlapping edges are paid for only once.

**Move.** Enumerate up to $p+1$ fresh pieces with their placements and anchor choices. Enumerate old witness sets matching the total number of fresh witnesses and their red count, accepting an exchange only if the result is a tree. Take the largest positive potential decrease or stop if there is none. Save the cheapest decoded solution seen, including initialization. Resolve ties by a fixed order throughout. Use at most $\lceil hn\rceil+1$ moves per branch.

For the correct guess apply F2 to the current tree and a fresh copy of $Y$. Every single group is an enumerated move. Deleting $a$ users from a load $m$ saves at least the fraction $a/m$ of its edge price in the potential, and a deleted red edge saves its entire site charge. Thus summing the available decreases separately at the **same** state and using (5), the largest nonnegative decrease $g$ satisfies

$$
ng\ge B+A-(\ln4)(1+1/h)C^\ast-F^\ast.
$$

There are at most $n$ groups, and every old share is counted once. If the decoded solution violates F1, then $ng>(\varepsilon-\ln(4)/h)C^\ast>C^\ast/h$ for $C^\ast>0$. But all states are feasible after decoding, so $\Phi\ge C^\ast+F^\ast$, while initially $\Phi\le 2C^\ast+F^\ast$. The total decrease is at most $C^\ast$. The prescribed number of moves suffices. When $C^\ast=0$ initialization is already optimal in this branch. Taking the cheapest output across guesses proves F1.

For fixed precision each move involves at most $p(p+1)$ witnesses on each side. Enumerating shapes, placements, site names, anchor choices and deletion sets takes polynomial time with degree depending on $\varepsilon$. At most $n$ purchases remain live. Each load is at most the edge depth, hence at most $h+1$. Clear input denominators by their product and harmonic denominators by $(h+1)!$. Recomputing loads keeps all working integers of polynomial bit length. No uniform precision speedup is asserted here.

## References

- [Lai and Xu (2016)](https://doi.org/10.1016/j.ejor.2015.10.003), *Improved algorithms for joint optimization of facility locations and network connections*. See also [Lai's thesis, Theorem 3.1](https://theses.lib.polyu.edu.hk/bitstream/200/8306/1/b28279608.pdf#page=75) for the model without opening charges.
- [Traub and Zenklusen, Section 3](https://arxiv.org/abs/2107.07403) develop the witness local search for Steiner tree. F2 adds the root-edge count restriction and groups blocks to meet it.
- [Companion note on k-Sum-of-Steiner, v1](https://github.com/LamKappa/research-results/tree/steiner-forests/k-sum/v1/results/steiner-forests/k-sum) supplies the binary decomposition and harmonic calculation. The balanced exchange proof and the opening-cost comparison above do not use its LP or color search.
