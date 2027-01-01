# Steiner Tree

The [Steiner problem in graphs](https://doi.org/10.1002/net.3230010302) asks for a minimum-cost tree spanning the terminals in an undirected graph. A tree can use additional vertices. Edge costs here are nonnegative rationals given in binary.

## Against the integer optimum

**[A 23/18-Approximation for Steiner Tree](group-rounding/README.md)** · v1 · AI research candidate

[Paper (PDF)](group-rounding/paper.pdf) · [LaTeX](group-rounding/paper.tex) · [Lean theorem](group-rounding/formal/DD/Finish.lean#L49) · [Verification](group-rounding/verification.md) · [Build](group-rounding/formal/README.md) · [History](group-rounding/CHANGELOG.md) · [Diagram](#path-group-rounding)

**Minimum-cost tree spanning the terminals.** On an undirected graph with nonnegative rational edge costs, a deterministic algorithm detects infeasibility or returns a tree of original edges in polynomial bit time. When the optimal tree has positive cost, the returned tree costs strictly less than **23/18** times as much. A zero optimum gives a zero-cost tree.

The algorithm uses the rooted groups and clocks of [Li, Zeng, Zhang and Zhang](https://arxiv.org/abs/2612.27841v1). It accounts for the cost of losing several possible connections together. The proof treats short configurations by a finite certificate and controls longer chains in blocks. The guarantee concerns the optimum on the original graph. The paper gives a separate rounding bound for the group relaxation.

Li et al. prove 1.288 in [Theorem 1.1](https://arxiv.org/pdf/2612.27841v1#page=2). Their [footnote 2](https://arxiv.org/pdf/2612.27841v1#page=3) separately reports 1.27913 + ε without a proof in that version. The 1.385 result below has a different benchmark, the hypergraphic partition LP.

## Against the hypergraphic partition LP

**[A 1.385-Approximation for Steiner Tree](approximation/README.md)** · v6 · Paper v3 · AI research candidate

The earlier algorithm returns an original-edge tree of cost at most **1.38499114** times the hypergraphic partition LP minimum in deterministic polynomial bit time. [Diagram](#path-approximation)

The algorithm detects infeasibility and returns a zero-cost tree when the optimum is zero. The polynomial has very large fixed parameters. The proof compares the same output to two equivalent partition formulations. It gives no guarantee of this strength for the bidirected cut relaxation.

Page 26 compares this proof with the one by [Ilya Hajiaghayi and Mohammad Hajiaghayi](https://arxiv.org/abs/2612.21415v1). Both proofs improve on ln 4 by allowing a surviving link to change an endpoint. They differ in how they account for these moves and combine local savings.

### Verification of the partition LP guarantee

[AI research path](approximation/research/route.md)

- [Theorem 1.1 and Proposition 3.1](approximation/paper.pdf) ([Earlier text · Hexagon 2612.02662v1](https://hexagonmath.org/2612.02662v1)) state the algorithmic and LP guarantees. Figure 3 on page 15 illustrates why two different reconnections are needed.
- [The certificate checker](approximation/check_certificate.py) checks the finite inequality in Section 7.4. [The Lean entry point](approximation/formal/ST/Addendum/Readback.lean#L48) connects the original graph, the output tree and the running time.
- [Verification](approximation/verification.md) maps claims to proofs and records the limits of the checks. [Changes](approximation/CHANGELOG.md) · [Editable source](approximation/paper.tex)

The [Steiner forests](../steiner-forests/README.md) notes study different constraints on the number of components or open facilities. The 1.385 bound here concerns a single tree.

## AI research path

### Path approximation

**A 1.385-Approximation for Steiner Tree**

[Research record and sources](approximation/research/route.md) · [Paper](approximation/paper.pdf) · [Verification](approximation/verification.md)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/research/steiner-tree/approximation/e2683e00b20c058b-dark.png">
  <img src="../../assets/research/steiner-tree/approximation/e2683e00b20c058b-light.png" alt="Research path for A 1.385-Approximation for Steiner Tree">
</picture>

### Path group-rounding

**A 23/18-Approximation for Steiner Tree**

[Research record and sources](group-rounding/research/route.md) · [Paper](group-rounding/paper.pdf) · [Verification](group-rounding/verification.md)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/research/steiner-tree/group-rounding/51890ea15bc983ff-dark.png">
  <img src="../../assets/research/steiner-tree/group-rounding/51890ea15bc983ff-light.png" alt="Research path for A 23/18-Approximation for Steiner Tree">
</picture>

[All research paths](../../RESEARCH.md)
