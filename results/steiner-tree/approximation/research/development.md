# How moving a link changed the Steiner tree argument

In [Traub and Zenklusen’s local search](https://arxiv.org/abs/2107.07403v1), a tree of witness links connects the terminals. An edge copy of cost $c$ shared by $t$ links contributes $cH_t$ to the potential, where $H_t=1+1/2+\cdots+1/t$. Removing one user releases its share $c/t$.

## Can we count a saving before the exchange?

Our work on k-Sum-of-Steiner suggested moving an endpoint of a surviving link. In [Figure 1](../paper.pdf#page=2), we insert $ox$ and delete $xy$. The link $yz$ survives, so $oy$ can become $oz$. A unit-cost edge copy isolating $y$ loses two users. Its potential drops by $H_3-H_1=5/6$, though the share of $xy$ was only $1/3$. An edge on the way to $z$ can gain a user, so only part of the saving may be available.

We brought this move and the idea of an advance rebate into Steiner Tree. We deduct the rebate when buying a connection and update it as users leave. To compare routings on a binary tree, we choose a preferred child at each fork. A [window](../paper.tex#L1077) contains the two child edges, the edges to any grandchildren and the paths that follow preferred children below them.

## Why the price changed

We decided to formalize the argument in Lean. Checking the actual paths exposed a missing charge in a prepublication candidate. At a fork with $k$ incoming links, changing $zu$ to $yu$ while keeping $yz$ forms a star. **Both child edges gain a user.** The receiving edge of cost $p$ goes from load $k+1$ to $k+2$, so its extra cost is $p/(k+2)$.

The arithmetic check used the same incomplete formula. We kept the window approach, revised the exchange and rebuilt the certificate with the [correct star price](../paper.tex#L1087). The [first public release](https://github.com/LamKappa/research-results/tree/86493b8f66c23894fd6d36a52114b121601a4ba9/results/steiner-tree/approximation) already used the corrected argument.

- **Protect the rebate.** At each site we kept the four key roles in [Figure 2](../paper.pdf#page=8). We designated additional users as guards to maintain minimum loads along the side paths. A request to remove a key or guard closes the site, even if the link is restored. Otherwise, deductions from nonkey users on the right arm and the excess harmonic drop pay for any decrease in the rebate ([Section 6.3](../paper.tex#L751)).
- **Pay the original request.** We split extra credit between $A=yz$ and $C=yx$ before seeing the deletion request. The prices together cover the bill. The exchange must pay for the requested links even when it deletes different ones. When $A$ is the only requested key and its credit is positive, the surviving $E=zu$ takes the endpoints $yz$ or $yu$. The cut determines which pair reconnects the tree, so each alternative must cover the price. Restorations come first, then these changes to $E$, then slides of incoming ends ([Sections 6.4–6.8](../paper.tex#L806)).
- **Combine the savings.** The new certificate treats incoming loads one and three, with rebates only at one. A [finite check](../verification.md#finite-computation) covers twelve levels and a [tail bound](../paper.tex#L1284) covers deeper edges. The [randomized path rule](../paper.tex#L1346) blocks two steps after each selection. Farther down a selected arm, all steps follow the preferred child, so the deviation needed to start another selection must occur off the arm. This keeps the windows edge-disjoint.

## Which moves can the search find?

The random choices prove that a suitable insertion exists. The deterministic search tests replacements of whole records. A [record](../paper.tex#L382) stores terminal pairs, original edge IDs, potential and the bill for used edge copies. Each affected old record contains a requested link. Since the number of requested links equals the number inserted, a fixed bound on the insertion size also bounds the number of replacements. [Section 6.7](../paper.tex#L976) shows that this neighborhood contains the repair.

Some link prices can be negative. To compare with the [partition LP](../paper.tex#L483), we subtract the stopping tolerance from the signed prices and truncate at zero. We keep one terminal from the comparison set in each zero-price component it meets. Every later threshold partition merges whole components, so the representatives hit the same parts. The [machine guarantee](../formal/ST/Addendum/Readback.lean#L48) ties both LP comparisons and the bit bound to one output of original edge IDs.

**For reuse**, check the connectivity assumption in [Section 6.6](../paper.tex#L923). One connected insertion cannot have links on both sides of a cut without crossing it. Disconnected insertions would need a different justification. The [dependency map](../README.md#dependencies) identifies the published tools used for the LP and machine bounds.

This is a retrospective account. The [standalone problem](problem.md) reconstructs the research goal. It differs from the original prompt. We did not test whether the result could be derived from that text alone.

[Paper and results](../README.md) · [Verification](../verification.md) · [CC BY 4.0 for both reading files](../LICENSE.md)
