# Verification of steiner-forests/k-median v3

**AI research candidate · F1 and F2 · 13 December 2026**

No human proof review is claimed. This note has not been peer reviewed or verified end to end in Lean.

**Web edition v3.** The checks below refer to the [v2 note](https://github.com/LamKappa/research-results/blob/4aada5eb89e3eab9318ce3f3a260e952ec87f4c6/results/steiner-forests/k-median/verification.md). The updated proof digest reflects only the display of set braces in the [prior text](https://github.com/LamKappa/research-results/blob/4aada5eb89e3eab9318ce3f3a260e952ec87f4c6/results/steiner-forests/k-median/proof.md). No proofs or diagnostics were rerun. The separate [Lean evidence in the combined paper v2](https://github.com/LamKappa/research-results/blob/bcbbf0ba87a9de36fa03da0c368ec012781b7157/results/steiner-forests/paper/verification.md) covers [F1](https://github.com/LamKappa/research-results/blob/bcbbf0ba87a9de36fa03da0c368ec012781b7157/results/steiner-forests/paper/formal/Steiner.lean#L151) and [F2](https://github.com/LamKappa/research-results/blob/bcbbf0ba87a9de36fa03da0c368ec012781b7157/results/steiner-forests/paper/formal/Steiner/Balance.lean#L1431).

## Mathematical checks

One additional AI reader examined the early English draft of F1 and F2. The same reader helped simplify the red-edge grouping and the parametric Kruskal initialization, so this review was neither blind nor independent of the drafting. The originating Codex session checked the final [English proof](proof.md) and found no unresolved error that would invalidate F1 or F2. Model critiques can share blind spots.

- **F2, Section 2.** Checked the complementary minors over the rationals. Removing $a(u)$ from $S$ when present prevents a selected top block from contributing along the same branch. In the other case the required principal determinant is 1 or 2. Checked that the two-way step permits contraction and that lifting a later group gives an exchange against the original tree.
- **F1, Sections 1, 3 and 4.** Checked the extra level in the harmonic calculation, the single red witness per facility piece, the tie sweep in Kruskal's algorithm and the common-state sum of potential decreases. Checked zero costs, repeated site names, physical service after expansion, the iteration cap and bit lengths. The dependency is [the companion note, v1, Section 2](https://github.com/LamKappa/research-results/blob/steiner-forests/k-sum/v1/results/steiner-forests/k-sum/proof.md#2-small-trees-and-their-witnesses).

## Finite diagnostic for the two-way step of F2

From this directory run `python3 -BI exchange.py`. The source review reran [the script](exchange.py) on macOS with Python 3.14.4 and its standard library. The expected and observed output was

```text
2 2
3 51
4 3726
5 557816
```

Each row gives the vertex count and the number of cases. With root zero, the script enumerates pairs of labelled trees having equal numbers of red edges, each red edge incident to the root. It enumerates the allowed connected block partitions of the second tree. Taking $p$ as the largest block size in each partition, it checks by direct search that some nonempty union of at most $p+1$ blocks permits a two-way, color-balanced exchange. Every case passed. No random seed or input files are needed.

The search tests existence. It does not execute the determinant-based block selection rule or the recursive partition in F2. It does not implement the facility algorithm or test F1's approximation ratio or running time.

## Reviewed files

SHA-256 digests for the displayed proof, unchanged diagnostic and fixed dependency

```text
da4a3d909d0ac2a915ea49cd9a2699d80653172c249ecb6f0f4aea017be014fd  proof.md
d89f51821f6870fea3f00855166328a8b03f4df9489c18f733c7e9f5d5a80023  exchange.py
2a47d17d6ad262a72a98665af9a1fc1fae8648b2bcf84fb7f719fb555d8f41f7  companion k-sum v1 proof.md
```
