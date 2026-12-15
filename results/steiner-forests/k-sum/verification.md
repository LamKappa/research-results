# Verification of steiner-forests/k-sum v4

**AI research candidate · 13 December 2026**

No human proof review is claimed. The note has not been peer reviewed.

**Web edition v4.** The checks below refer to the [v3 release](https://github.com/LamKappa/research-results/blob/8a85d59cc5c37a9ad2bc7a1e7e98277c08f94094/results/steiner-forests/k-sum/verification.md). Only the formula display and page references changed. The updated digest identifies the displayed [proof](proof.md), which has the same mathematical content as the [prior text](https://github.com/LamKappa/research-results/blob/8a85d59cc5c37a9ad2bc7a1e7e98277c08f94094/results/steiner-forests/k-sum/proof.md). No proofs or diagnostics were rerun.

## Lean coverage

| Claim | What was checked |
| --- | --- |
| K1, output | [`KSum.k1`](formal/KSum.lean) proves that a deterministic program on every legal encoded input detects infeasibility or returns a physical forest and a rational dual chain satisfying the stated inequalities. `KSum.rejection` proves the component-count criterion. `KSum.exact_output` covers every purchased ID by the extracted trees. |
| K2 | [`KSum.k2`](formal/KSum.lean) gives the gap bound with both minima attained. It applies to all feasible finite instances with nonnegative real costs. |
| K1, time | **The standalone project does not cover standard bit time.** Section 6 of the [note](proof.md#6-bit-complexity) gives the paper argument. The Lean proof uses a [variant](formal/README.md#reading-the-guarantees). Termination and counts for selected operations do not establish a bound on all computation and memory accesses. |

This evidence covers only the indicated parts of K1 and K2. F1, F2 and the combined paper as a whole remain outside this review. The [K1 time guarantee](https://github.com/LamKappa/research-results/blob/bcbbf0ba87a9de36fa03da0c368ec012781b7157/results/steiner-forests/paper/formal/Steiner.lean#L92) has a separate [verification record in the combined paper v2](https://github.com/LamKappa/research-results/blob/bcbbf0ba87a9de36fa03da0c368ec012781b7157/results/steiner-forests/paper/verification.md).

## Replay and independent checks

The [replay command and claim map](formal/README.md) cover all 17 proof modules. The source build used Lean 4.35.0 on macOS arm64, one thread, a new project build directory and the pinned public dependency cache. Lake used local package paths with network access disabled. A cold project build took about 92 seconds and reported about 2.6 GB maximum resident size. Fetching or compiling dependencies from scratch was outside this measurement.

Two AI reviewers who did not implement the proofs examined the mathematical statements against the v2 note and the [v1 paper](https://github.com/LamKappa/research-results/tree/steiner-forests/paper/v1/results/steiner-forests/paper). Both used the same host and SDK.

- One reviewer specified 28 targets using independent definitions of the physical and fractional costs. A single-file check combined the 17 modules in dependency order, removing internal imports. The reviewer froze the targets, checked all applications and transitive axioms, then reran the check. We also checked the same targets against the modular build.
- Another reviewer built the 17 modules twice from clean project directories and independently defined the feasible forests, fractional objective values and dual constraints. The resulting module objects agreed byte for byte. The review included kernel replay and an axiom audit of 654 indexed names.
- The only axioms found were `propext`, `Classical.choice` and `Quot.sound`. The main declarations and the two sets of review targets also passed export checks with `leanchecker`, `leanchecker-paranoid`, Nanoda and lean4lean. These checks share the Lean exporter and the same SDK. The mapping to the prose rests on a separate reading.

Full input and output tests covered infeasibility, isolated terminals, duplicate terminal records, zero costs and parallel edges. Positive-cost tests covered initialization. The full positive-cost search was not run. Even with two terminals, one unit edge, $k=1$ and $\varepsilon=1$, the color-vector list has more than $2^{81920}$ entries.

## Earlier AI checks of the mathematical note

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

Each row gives the number of vertices and the number of cases. For each positive quota below the vertex count, the script enumerates simple old forests of that size, label sets of size at least two and weights from $\lbrace 0,1,3\rbrace$. It tests a star on the labels, truncated to the quota. It compares the maximum refund over all feasible old deletions with the exact threshold sum at $0,1,2$. All cases agreed. No random seed or input files are needed.

This checks one replacement identity on small inputs. It does not implement the approximation algorithm, compute the dual, test the asymptotic time bound or establish K2.

## Source fingerprints

SHA-256 of the formal build inputs is `214f728f3ee6a3778d15046f3d3b94f1b4b825f8d3d0d9dfe67884fd964ef1ee`. Hash the UTF-8 list of the 17 Lean sources, `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` in ascending relative-path order under `formal/`. Each line contains the lowercase SHA-256 of that file, two spaces, its slash-separated path and a final LF.

```text
79cf8df042befe82fded701d4b557bbf7388b5028feeaa51118838fac989ed16  model.md
d3101c51d8a7305adb3fa25ac0ae7c5b4fbc6e1cae48fde6d7841ca18e37d7e0  proof.md
a96c2fdd1f7fac4aacbe4f1fb2c0e8229e941e7de6ed52f664bcd5b577128d2d  refund.py
a2df8d3b908b1504f61377a89a91a431bf90ee3df33405f93e700c34e77776f8  formal/KSum.lean
ae8860795c744aaa5ad3988363a4bb5cd97bdd97977f66f80b603fd2dba9c0c8  formal/lake-manifest.json
```
