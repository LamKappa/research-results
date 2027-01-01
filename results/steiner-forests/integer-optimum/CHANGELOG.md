## v3 · exposition · 1 January 2027

Manuscript **2.4** revises the [v2 article](https://github.com/LamKappa/research-results/blob/0cc504a7d45b89c26b3a8f46c750895274fa22e1/results/steiner-forests/integer-optimum/paper.pdf). Theorem 1.1 now spells out that both LPs have rational minimizers. See the [example of simultaneous deletion](paper.pdf#page=5), the [proof outline](paper.pdf#page=7) and the [two minimizers](paper.pdf#page=14). The algorithm, the cost-dependent LP, the approximation guarantee and the proof inputs are unchanged.

The [45 statements](verification/theorems.md) retain their numbers. The [verification guide](verification.md) lists the checks for this text and links to the earlier build records. The [contribution statement](paper.pdf#page=113) describes the scope of human review.

## v2 · improvement · 1 January 2027

The deterministic forest from [v1](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/README.md) now has a 1.6563 guarantee against the cost-dependent LP in Theorem 1.1. The program writes the forest and a sparse LP together. The proof gives the exact binary projection, the bound at every real feasible point and the polynomial bit cost of both outputs.

The separate [single-path sampler](https://github.com/LamKappa/research-results/blob/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation/verification/theorems.md#thm-random) retains its 1.67835 expected bound against the integer optimum. Its paper constructs a different LP.

**Clarification for readers of v1.** In Proposition 21 and Lemma 22 use one nonnegative rational rate per distinct vertex block and count every occurrence with its own duration. In the high-rate case with no required path crossing the block, compare a sole inside endpoint to both ends of the first demand on the current list. The [applications in v1](proof.md#scope-of-the-physical-comparison) satisfy these conditions. The original integer guarantee is unchanged.

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Lean theorem](formal/RP/SF165LP/Result.lean#L44) · [Verification](verification.md)
