## v4 · guide · 2026-12-16

The [standalone question](research/problem.md) gives the graph model and the goal of improving on ln 4. The [guide](research/development.md) traces the exchange argument and explains the cost of changing a link endpoint. The paper remains at v2. All published proofs and certificate files are unchanged.

## v3 · editorial · 2026-12-16

A Markdown spacing command appeared as a comma between the approximation factor and OPT in [Theorem 1 on GitHub](README.md#results). The factors multiply. The [v2 paper](paper.pdf), source, proof files and certificate are unchanged.

## v2 · correction · 2026-12-16

**Related work and credit.** Page 24 of the [paper](paper.pdf) compares the exchange arguments and guarantees with [Hajiaghayi and Hajiaghayi, arXiv:2612.21415v1](https://arxiv.org/abs/2612.21415v1). Their arXiv submission and the [first GitHub release](https://github.com/LamKappa/research-results/releases/tag/steiner-tree/approximation/v1) here both date to 14 December 2026 UTC. These records establish no order of discovery.

The algorithm, theorem statements, proofs, Lean files and certificate checker are unchanged. See the [verification record](verification.md) for the checks carried over from v1.

## v1 · initial · 2026-12-14

The [paper](paper.pdf) gives a deterministic 1.385-approximation for Steiner Tree and compares the returned tree with the hypergraphic partition LP. This version includes a [finite certificate check](check_certificate.py), [Lean proofs](formal/ST/Addendum/Readback.lean#L48) and a [record of the verification](verification.md).

