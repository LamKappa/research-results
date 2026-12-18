# Argument

**AI research candidate · v1 · Manuscript dated 17 December 2026**

The complete argument is in the [paper](paper.pdf) and its [single-file source](paper.tex). The [matching index](verification/theorems.md) binds the exact bytes and gives page numbers and proof locations. The tree data used by the finite response rule are part of the [Lean source](formal/RP/Receipt/Grid.lean).

| Part of the paper | Role |
| --- | --- |
| Sections 1–2 | Statements A, B, C. Proposition 1 exposes the common comparison. Lemmas 2 and 3 select batches, subtract the shared group charge and close the fixed-depth recursion. |
| Sections 3–4 | Lemmas 4–7 justify the lifetime charge, real-edge replay, withdrawal and search. |
| Sections 5–7 | Lemmas 8–9 and 11 give the deletion test, simultaneous lists and sparsity estimate. Proposition 10 is the rejection inequality to be proved. |
| Sections 8–11 | Proposition 12 and Lemmas 13–15 price a single common choice of paths. They account for visible capacity, expansion of calls and the concentration of nearby items. |
| Sections 12–15 | Lemma 16 certifies all six response rules. Lemma 17 controls separation of meetings. The remaining argument allocates the revenue across records and across time, then averages missing rows. This completes Proposition 10 and hence Proposition 1. |
| Sections 16–18 | Integer lifting, fractional descent, the finite uniform sample and the execution bounds prove A, B and C. |
| Section 19 | Formal entry points, checks, limitations and disclosure. |

The comparisons can use the unknown forest. Every actual output edge comes from a computed witness in the input graph. The distinction matters in particular for the failed search, which delivers an inequality without buying any of the paths used in its proof.

## Notation across sections

| Quantity | Meaning and use |
| --- | --- |
| $P$, $F$, $T$ | The paid prefix is part of the algorithm. A minimal completion $F$ and its cost $T$ belong to the comparison. In Section 16 the same bounds use the linear form $T=c^\top x$ in a feasible LP point. |
| $U$, $i$, $y_U$, $y_i$ | A growth record includes a time interval. Its signature $i$ is the set of separated demand indices. The total exposure $y_i$ sums all the record durations $y_U$ with that signature. |
| $a$, $w_i$ | The charge for live history groups and the refunds come from one comparison. Their signs in the stopping and purchasing bounds make the descent work. |
| $Q_j$, $I_j$, $x_j$ | A proposed order has physical edges, claimed signatures and a weight. After a batch is chosen the surviving claims can shrink. The edge union is still purchased. |
| $v_i$, $v$, $\bar v_i$ | The aggregate order weight claiming row $i$ differs from the per-table response $v$ and its average $\bar v_i$ used in a price update. |
| $D$ | The decision depth in Section 2. Sections 9–11 use this letter locally for the factor applied to auxiliary path costs. |
| $n'$ | The number of vertex identifiers retained from the input in the resource analysis. In Sections 12–15 it can be a local count of owners at three positions. |
| $k$, $p$, $J$ | These are fixed price coefficients, with $J=pr$ for the target $r$. There is no input parameter limiting the number of components. |

The [LP rows](formal/RP/SF85/OfferRows.lean) expose the common refund condition. The [sampling rule](formal/RP/SF85/Random.lean) uses the individual orders. The [computation theorem](formal/RP/Tempo/SyncFinal.lean#L71) binds these different outputs to the same graph model.
