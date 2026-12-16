# Steiner Tree

The [Steiner problem in graphs](https://doi.org/10.1002/net.3230010302) asks for a minimum-cost tree spanning the terminals in an undirected graph. A tree can use additional vertices. Edge costs here are nonnegative rationals given in binary.

| Paper | Guarantee | Status |
| --- | --- | --- |
| [A 1.385-Approximation for Steiner Tree](approximation/README.md) | One deterministic algorithm returns an original-edge tree in polynomial bit time. Its cost is at most 1.38499114 times the hypergraphic partition LP minimum. | Paper v2 · web v5 · AI research candidate |

The algorithm detects infeasibility and returns a zero-cost tree when the optimum is zero. The polynomial has very large fixed parameters. The proof compares the same output to two equivalent partition formulations. It gives no guarantee of this strength for the bidirected cut relaxation.

Page 24 compares this proof with the one by [Ilya Hajiaghayi and Mohammad Hajiaghayi](https://arxiv.org/abs/2612.21415v1). Both proofs improve on ln 4 by allowing a surviving link to change an endpoint. They differ in how they account for these moves and combine local savings.

## Research and verification

[AI research path](approximation/research/route.md)

- [Theorem 1 and Proposition 2](approximation/paper.pdf) ([Hexagon 2612.02662v1](https://hexagonmath.org/2612.02662v1)) state the algorithmic and LP guarantees. Figure 3 on page 13 illustrates why two different reconnections are needed.
- [The certificate checker](approximation/check_certificate.py) checks the finite inequality in Section 7.4. [The Lean entry point](approximation/formal/ST/Addendum/Readback.lean#L48) connects the original graph, the output tree and the running time.
- [Verification](approximation/verification.md) maps claims to proofs and records the limits of the checks. [Changes](approximation/CHANGELOG.md) · [Editable source](approximation/paper.tex)

The [Steiner forests](../steiner-forests/README.md) notes study different constraints on the number of components or open facilities. The 1.385 bound here concerns a single tree.

## AI research path

[Research record and sources](approximation/research/route.md) · [Paper](approximation/paper.pdf) · [Verification](approximation/verification.md)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/research/steiner-tree/approximation/e2683e00b20c058b-dark.png">
  <img src="../../assets/research/steiner-tree/approximation/e2683e00b20c058b-light.png" alt="Research path for A 1.385-Approximation for Steiner Tree">
</picture>

[All research paths](../../RESEARCH.md)
