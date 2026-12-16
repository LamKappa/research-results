# What one witness forgets

A pair that loses at one precision can tie at the next. That is why we search for a witness and count the winners in separate passes.

We arranged this retrospective by dependency for teaching. It makes no claim about the order of discovery. We reconstructed the [problem](problem.md) after the work. It does not reproduce the original prompt, and we ran no experiment using it alone.

## A tie that disappears and returns

In the [paper’s example](../paper.tex#L250), take $A=(0,1)$ and $D=(-1,0)$. At $k=1$, the pairs $(0,1)$ and $(1,0)$ both give zero. [Section 3.1](../paper.tex#L195) turns minimization into maximization. Here each entry $z$ becomes $8-z$.

| Original indices | Rewards | Sum after dropping one bit from each reward | Full sum |
| --- | --- | --- | --- |
| $(0,1)$ | $(8,8)$ | $4+4=8$ | $16$ |
| $(1,0)$ | $(7,9)$ | $3+4=7$ | $16$ |

Restoring the bits gives $2(8)+0$ and $2(7)+2$. The first pair certifies the minimum, but a count restricted to its branch gives one instead of two.

We group left indices into blocks. For a fixed block and index sum, a pair one point behind can at most tie in the next bit. Among current winners we [test the four bit pairs](../paper.tex#L303), choose the largest attainable bit sum and locate one winner by repeated halving. At full precision we [recount](../paper.tex#L398) over the whole block, dropping the bit restriction. We sum only over globally winning blocks. Each left index belongs to just one block and fixes its right partner.

## What changes when we replace the product routine

At a fixed index sum, matching the winner’s score means a change on the left cancels the change on the right. [Section 4](../paper.tex#L258) matches both the score difference and the index displacement. The latter keeps other diagonals out. This reduces the [controller’s queries](../formal/Evidence/Control.lean#L14) to selected entries of a sparse matrix product.

**Reusing a counting routine.** For Theorem A we use [Real 3SUM v1, Lemma P, Section 3, equation (1)](https://github.com/LamKappa/research-results/blob/c445d219781e87a60e66db52ad76e2c4ea5d7dfd/results/3sum/real-ram/paper.tex#L250) with one bucket, unit record weights and scale one. This uses neither three-list search algorithm. Starting from one keeps all wide values integral. We [retained 56 Lean modules and the toolchain selector](../LICENSE.md) and [proved the integer simulation](../formal/IntegerAP.lean#L406). The upstream program leaves its counts in memory and returns a pointer. We still pay for [reading every count](../formal/IntegerAP.lean#L451), each doubling and [ordinary word operations](../formal/Evidence/Prescribed.lean#L20).

**Recovering a count from one residue.** For Theorem B, [Appendix A](../paper.tex#L492) replaces the row codes with lifted transforms and [combines several residues](../paper.tex#L646) to recover general counts. For the v3 Lean proof we used a tighter bound. With $N$ padded output positions and $b$ blocks of length $b$, one batch has $Nb$ requests. The row key includes the winning left index. It [fixes the left block](../formal/Evidence/OnePrime.lean#L31), so the row occurs at most once per position. A [request band](../paper.tex#L326) of width $\Delta$ can be occupied only if some row occurs at least $\Delta$ times. Thus $\Delta\le N$ and $\lfloor Nb/\Delta\rfloor\ge b$. A prime above that capacity [recovers each local count exactly](../formal/Evidence/OnePrime.lean#L86) because a block has only $b$ candidates.

**Before reusing this shortcut**, check both the number of requests per row and the maximum count per request. Repeated records in a general product can increase a count without creating a single new request. In that setting the row bound alone cannot justify reading a residue as an exact count.

Both reading files are covered by [CC BY 4.0](../LICENSE.md).
