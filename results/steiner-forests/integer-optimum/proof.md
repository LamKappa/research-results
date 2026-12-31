# Reading the proof

**AI research candidate · steiner-forests/integer-optimum/v1**

[Manuscript](paper.pdf) · [Source](paper.tex) · [Statement map](verification/theorems.md) · [Formal proof](formal/Candidate.lean#L15) · [Verification](verification.md)

## Main theorem

Theorem A concerns a finite undirected multigraph, nonnegative rational edge prices and a list of mandatory original pairs. With no partition supplied, a fixed deterministic program either reports infeasibility correctly or returns a forest $A$ of original edge indices satisfying

$$
10000 c(A) \le 16563 c(F)
\qquad\text{for every feasible edge set }F.
$$

The run is polynomial in the binary input length including both transfers. [The statement](formal/Candidate.lean#L15) binds the comparator, answer and running program together. [The optimum formulation](formal/Candidate.lean#L30) also records the zero-cost case.

## How the two alternatives fit

1. **One history and one completion.** Section 2 gives the recursive decision. At each node, fix a minimal optimum completion in the proof. Its recorded growth history determines the quantities used for both estimates. The [combination](formal/RP/SF165/App/Combine.lean#L39) passes the same comparison data to stopping and procurement.
2. **Stopping.** The trial procedure in Section 4 keeps the connections already made. Sections 5–6 analyze it by cutting a comparison tree at selected leaves and repricing the pieces. A late reduction of a maximum prize needs a path witness. For the middle interval it suffices to keep the fresh points with nonnegative continuation benefit. The [stopping procedure](formal/RP/SF165/Stop/Program.lean) compares actual delivered costs. A trial link never becomes a free purchased edge.
3. **Buying.** Sections 7–13 build orders and compare their physical costs. The order must detect a space of signatures. After removing auxiliary edges, its surviving claims still have witnesses on the original graph. The [refund](formal/RP/SF165/Ledger/Receipt.lean#L19) is fixed before pricing or pooling. It bounds the simultaneous deletion of real comparison edges for any surviving collection.
4. **If all searches fail.** Sections 14–16 compute a single response by [maximum closures](formal/RP/SF165/Joint/Tally.lean#L16). A common threshold couples the choices on related signatures. The [local tests](numbers/README.md) check whole price regions and the [transfer inequality](formal/RP/SF165/Joint/Transfer.lean#L56) handles every compatible assignment simultaneously.
5. **Why the charges fit.** Sections 17–19 follow the endpoints of one last demand per comparison tree. Two bounded partitions and a rank test pay for earlier connections while preserving a specified set of unused crossings. Sections 20–25 use this same [budget](formal/RP/SF165/Supply/Integrated.lean#L61). The public and real-edge parity arguments have disjoint time allocations. The port rank test gives the upgrades only at permitted ports. [Position payments](formal/RP/SF165/Rate/LocalCharge/Final.lean#L65) and [mixed payments](formal/RP/SF165/Stop/Mixed/Complete.lean#L75) enter the [common inequality](formal/RP/SF165/Ledger/SheetGrant.lean#L21).
6. **Back to the original pairs.** [The proof assembly](formal/RP/SF165/App/Theorem.lean#L10) discharges the payment requirement. The depth argument in Section 2 starts from the factor-two reverse deletion. The separate execution proof in Section 26 and [`R65.execution`](formal/RP/SF165/App/Forest.lean#L11) fixes both arithmetic accounts and the bit program for the same output.

The [earlier version of the algorithm](https://github.com/LamKappa/research-results/tree/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation) has separate claims for a cost-dependent linear relaxation and a sampling rule. Neither is needed as a premise here. The new factor concerns the deterministic answer and the integer optimum.
