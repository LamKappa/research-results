# Verification of A 5/2-Competitive Algorithm for Closed Online TSP with Unknown Locations

**AI research candidate · online-tsp/unknown-locations/v2 · 1 January 2027**

The server learns the location and release time of a request together, at its release. No human proof review is claimed.

[Paper, version 2 (13 pages)](paper.pdf) · [TeX](paper.tex) · [Previous edition](https://github.com/LamKappa/research-results/blob/44c133a609d4d4c7e99d57483333e61a4191921b/results/online-tsp/unknown-locations/README.md)

This revision changes the exposition only. The statements and arguments were compared with the preceding manuscript. The Lean sources, dependencies and computational evidence are unchanged. No new Lean build is claimed.

| Current file | SHA-256 |
| --- | --- |
| `paper.tex` | `6e653bddebd87beddc6ca108a0da82b929252f3fd99172c8d295fbfd28cf6f60` |
| `paper.pdf` | `af0c947a39a64a632f820ac2f0056ec1ce114cd39b8be475a8ba15a8705783bd` |

The four earlier theorems are now [1.1](paper.tex#L125), [1.2](paper.tex#L134), [5.1](paper.tex#L442) and [9.1](paper.tex#L730). The first two arguments are on pages 3–6, the priority restriction and converse on pages 7–10, and the two-release-time algorithm on pages 11–12. Historical page numbers in the declaration index refer to version 1.

## Earlier verification record

The checks, dates, hashes and manuscript locations below refer to [the preceding edition](https://github.com/LamKappa/research-results/blob/44c133a609d4d4c7e99d57483333e61a4191921b/results/online-tsp/unknown-locations/verification.md) or the earlier versions identified there. The new text retains the same mathematical claims.

**AI research candidate · online-tsp/unknown-locations/v1 · 23 December 2026. No human proof review is claimed.**

This [paper](https://github.com/LamKappa/research-results/blob/44c133a609d4d4c7e99d57483333e61a4191921b/results/online-tsp/unknown-locations/paper.pdf) gives a deterministic $5/2$ competitive ratio on general finite calendars. Locations and release times are disclosed together. The [model](model.md) specifies the benchmark, explicit service actions and the two event conventions. The [index of 68 declarations](verification/declarations.md) points to individual source lines.

## Theorems

| Paper | Primary declarations | What is established |
|---|---|---|
| Theorem 1, pp. 1–4 | [UnknownLocations.Cost.main](formal/Result.lean#L75) and [UnknownLocations.Cost.U1](formal/General.lean#L71) | One concrete static program and a fixed controller with a polynomial chosen before the calendar. The selected route is the cheaper of the lifted static tour and Prim insertion. The first entry includes the retained frame and charge. |
| Theorem 2, pp. 1–4 | [UnknownLocations.Cost.general_transfer](formal/Result.lean#L58) and [UnknownLocations.Cost.U2](formal/General.lean#L67) | A fixed rational factor at least one, a [static tour guarantee](formal/Sites.lean#L110) and a [standalone machine](formal/General.lean#L9). The program uses only the disclosed distinct-site matrix and restores every label. |
| Theorem 3, pp. 5–8 | [UnknownLocations.Observed.U4](formal/Companion.lean#L7), [UnknownLocations.Observed.sandwich](formal/Scope.lean#L22) and [UnknownLocations.Observed.both_domains](formal/Scope.lean#L32) | Reverse extraction from a priority witness with readable order, plus the forward inclusion and equality of rational lower cuts. The same conclusion holds with competition on all calendars or only those with at most two dates. |
| Theorem 4, pp. 9–10 | [UnknownLocations.Checkpoint.U6](formal/TwoDates.lean#L122) | A fixed pair of bit machines for simultaneous packets. The statement includes empty input, the first instruction sequence, the replacement, physical execution, strict-prefix causality, total bit cost and $12A\le29C$. |

The full controller claims use [Certified](formal/Result.lean#L42) and [WireRun](formal/Wire.lean#L93). The named U1 and U2 statements use [Guarantee](formal/Front.lean#L114) and the controller's queue abstraction. The two primary Result declarations additionally prove the transfer of the actual previous output string and the size of posted instructions. Each call consumes one row. The event device processes all ties before dispatch.

## Lemmas, figures and boundaries

| Paper | Main checks | Interpretation |
|---|---|---|
| Lemma 1, p. 2, (1)–(2) | [UnknownLocations.Paper.lemma_one](formal/Batch.lean#L103) and [minimum](formal/Batch.lean#L38) | Both bounds hold for the selected output. The proof bounds the Prim insertion routine against a comparison tree, without requiring identical tie choices in two MST implementations. The tree suffix starts at the first actual service of a batch label. |
| Lemma 2, p. 6 | [UnknownLocations.Reverse.only_old](formal/Extract.lean#L126), [total_travel](formal/Projection.lean#L81) and [charge](formal/Projection.lean#L255) | Projection onto depot copies, without leaves or with exactly one cut between old and new service blocks. The one split costs at most one static optimum after projection. |
| Lemma 3, p. 9 | [UnknownLocations.Checkpoint.path_price](formal/OpenPath.lean#L12), [plan_spec](formal/OpenPath.lean#L98) and [plan_time](formal/OpenTime.lean#L20) | Tree and matching costs for the same open order. The parity edge is virtual. The tree spans all currently disclosed labels. The retained order visits only those required. |
| Figure 1, p. 3 | [test_eq](formal/Smoke.lean#L50) and [four evaluations](formal/Smoke.lean#L54) | The third example has starts 4 and 10 and final return 14. The small-dimension shortcut has a proof of equality to the reference program. The offline value 7 follows from the service at the site at distance 3 released at time 4. |
| Figure 2, p. 6 | [trial construction](formal/Gadget.lean#L7) and [validity](formal/Gadget.lean#L88) | A schematic with three copies, a common depot and new leaves on two copies. Only the displayed parameters and incidence are illustrative. |

**Priority and the rate sets.** [Priority](formal/Priority.lean#L14) requires feasible timed service histories and prior-departure laws on all calendars. [Feed](formal/Streaming.lean#L9) records actual service order under silent continuation. The [replay proof](formal/Streaming.lean#L60) constructs the simulator. The static output machine receives no first-service time, chosen trial, optimum or advice about future rows. The formal guarantees use rational constants. Real infima follow from density, as explained in Section 8.

[RatesFor](formal/Scope.lean#L18) varies the performance domain alone. Its false case still requires the cost law on calendars covered by [Two](formal/Observed.lean#L24). The true case also requires the all-calendar cost law. For the actual class use behaviors realized by feasible causal polynomial-time policies, with prior departure interpreted physically. [IncludesBatches](formal/Scope.lean#L10) holds because every certified controller of Section 3 is such a policy and its frame stores the disclosed rows. The service order and priority laws for those controllers are separately proved. [Implemented](formal/Scope.lean#L40) is a concrete sufficient family. An arbitrary service-order observer or a witness for [Outer](formal/Rates.lean#L10) does not establish online implementability. No claim covers an unrestricted converse.

**Checkpoint.** The [two-time decomposition](formal/Packets.lean#L23) and [Online](formal/TwoDates.lean#L110) refer to entire equal-time packets. [Session](formal/TwoDates.lean#L23) charges the complete first reply on the second call. [Installation](formal/TwoDates.lean#L87) retains commands with start strictly earlier than the update, including a prefix still in motion. The [open stop](formal/Checkpoint.lean#L48) includes no implicit depot return. The line example and parameter explanation in Section 10 are expository. The proof uses the fixed clock in (7) and needs the tree estimate for its first tour. The theorem does not give a general-calendar improvement.

## Reproduction

Use Lean 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, its bundled Std and Lake, and Python 3.10 or later. The [toolchain pin](formal/lean-toolchain), [Lake configuration](formal/lakefile.toml) and [empty external dependency list](formal/lake-manifest.json) are included. With the SDK on PATH run from the directory containing this file

~~~sh
python3 -BI verification/replay.py
~~~

The [runner](verification/replay.py) copies only the [186 inputs](verification/inputs.json) into a new directory. It unsets LEAN_PATH, requests one Lean thread and runs a clean build with no remote cache and warnings as errors. It prints the output directory. There it stores the statement types and interface definitions, name inventory, per-name axioms and four evaluations. The [targets](verification/claims.json) and [expected summary](verification/result.json) permit direct comparison. The theorem statements do not rely on the example evaluations.

The source-side and independent AI runs used separate empty directories on the same Darwin arm64 host and the same SDK. All 183 project modules, 68 selected theorem types and four example outputs agreed. The independent reader also enumerated the two project namespaces separately. For the 4,158 non-internal names, transitive dependencies contained only propext, Classical.choice and Quot.sound or subsets of these. No additional axioms, unproved placeholders or native decision axioms were found. The review used the same Lean kernel and standard library. This is a polynomial bit bound, with no practical runtime claim for the general matching evaluator.

For the typeset article, copy [paper.tex](https://github.com/LamKappa/research-results/blob/44c133a609d4d4c7e99d57483333e61a4191921b/results/online-tsp/unknown-locations/paper.tex) to a clean directory and run pdfLaTeX three times with shell escape disabled. It uses TikZ and newpx. The [identity record](verification/identity.json) binds the source, PDF, diagram, project, target list and replay results. The [AI disclosure](AI.md) and [rights notice](LICENSE.md) apply to this candidate.

## Release identity and layout

The release tag for the [11-page paper](https://github.com/LamKappa/research-results/blob/44c133a609d4d4c7e99d57483333e61a4191921b/results/online-tsp/unknown-locations/paper.pdf) and its [TeX source](https://github.com/LamKappa/research-results/blob/44c133a609d4d4c7e99d57483333e61a4191921b/results/online-tsp/unknown-locations/paper.tex) is `online-tsp/unknown-locations/v1`. The source and additional AI readers checked the theorem statements, labels, algorithms, figures, proof boundaries and program interfaces. The release edit to the TeX removed a local status comment. A clean three-pass build produced exactly the reviewed PDF. The page images also matched all eleven reviewed renders. The source and configuration of the Lean project, the replay program, targets and results are unchanged.

| Object | SHA-256 |
|---|---|
| paper.tex | 8e8eeaefe09d1e60063ff175ce63db19d180fa2f450b8a91bf010530bc28d6fc |
| paper.pdf | 64c17e4e1dcfd0029c509987c834c3faabd1c3283c72a52e2caeb37f9cc7fbc2 |
| Lean and Lake inputs, including paths under formal/ | 2caf68a44ecfc42d9c0187a5ecf5a43590f3fc6b08028c8c2c63122b46b88a65 |
| Independent and source replay summary | 49c9b54f6e82711d19c2d80b3d156a7e5573a53d378d862b93e066b2d213ba59 |

The [release page](README.md) explains the distinction between the historical homing problem and the row-by-row disclosure model. See the [technical history](research/route.md) and [license record](LICENSE.md) for adaptations and reuse.
