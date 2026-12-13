# Verification of steiner-forests/k-sum v2

**AI research candidate · K1 and K2 · 13 December 2026**

No human proof review is claimed. This note has not been peer reviewed or verified end to end in Lean.

## Mathematical checks

Two additional AI readers examined parts of an earlier English draft. Their comments led to clarifications. The originating Codex session checked the final [English proof](proof.md) against the stated model. It found no unresolved error that would invalidate K1 or K2. These checks can share blind spots.

- **K1, Sections 1–3.** Checked expansion to physical paths, splitting to exactly $k$ components and the harmonic charges. When a new witness tree is too large, any $s=n-k$ of its witness edges fill the quota. Its capped count then equals all the residual demand.
- **K1, Sections 4–6.** Checked why the table search can minimize the raw piece price. Color collisions can only lower the estimated refund, and the harmonic bound applies to the returned piece. Checked the threshold grid, positive and zero tail integrals, rational scaling and iteration bound. The tree recurrence uses the leaf compatibility data obtained from the table.
- **K2, Sections 1 and 5.** Checked feasibility for every column, including those larger than the search limit, and the limit with the LP held fixed.

## Finite diagnostic for K1, equation (2)

From this directory run `python3 -BI refund.py`. The source review reran [the script](refund.py) on macOS with Python 3.14.4 and its standard library. The expected and observed output was

```text
2 3
3 144
4 6435
5 351780
```

Each row gives the number of vertices and the number of cases. For each positive quota below the vertex count, the script enumerates simple old forests of that size, label sets of size at least two and weights from $\{0,1,3\}$. It tests a star on the labels, truncated to the quota. It compares the maximum refund over all feasible old deletions with the exact threshold sum at $0,1,2$. All cases agreed. No random seed or input files are needed.

This checks one replacement identity on small inputs. It does not implement the approximation algorithm, compute the dual, test the asymptotic time bound or establish K2.

## Reviewed files

SHA-256 digests for this check

```text
c61c0c536875e7009ab4b9b4c5a7db8cca840abfc849d43436e07261056bff1c  proof.md
a96c2fdd1f7fac4aacbe4f1fb2c0e8229e941e7de6ed52f664bcd5b577128d2d  refund.py
```
