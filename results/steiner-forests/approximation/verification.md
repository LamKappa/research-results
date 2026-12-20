# Verification of steiner-forests/approximation v2

**AI research candidate · v2 · 20 December 2026**

No human proof review is claimed for the manuscript as a whole. The [contribution statement](AI.md) describes the specific mathematical questions Xu examined. This record distinguishes statement alignment, compilation, kernel checks and finite tests. See [the rights notice](LICENSE.md) for the scope of this GitHub release.

## Scope of the v2 revision

This revision updates the [contribution statement](AI.md), the [research path](research/route.md) and the manuscript's end matter. It adds a source note on the deletion argument. The [original edition](https://github.com/LamKappa/research-results/releases/tag/steiner-forests/approximation/v1) fixes the mathematical baseline. The mathematical text, proofs, formal inputs, checkers and certificate data are unchanged.

For v2 we recompiled the manuscript in separate clean directories, inspected all 62 pages and checked the 20 named statements against the 200 distinct Lean theorem locations. We reran the inventory and pointer checks, the exact response-table checker and the test with a deliberately damaged table. Separate AI reviewers checked the revised attribution, diagram and changes against v1. The Lean build, axiom queries, proof replays and program tests described below are earlier checks of the same inputs. This revision did not rebuild Lean or rerun the kernel checks.

## What the proof covers

The [statement map](verification/theorems.md) gives exact PDF and TeX digests, page numbers, and formal declaration locations for A, B, C and the seventeen named supporting statements. The [index data](verification/claims.json) include the reported axiom list for each linked theorem. The source used in each check has the following identifiers.

| Input | SHA-256 |
| --- | --- |
| [Manuscript, 62 pages](paper.pdf) | `45ee7fcea57dac814920c8ea5b3afb77b550993f3ecbe98083dd4fd0bd985d49` |
| [Manuscript source](paper.tex) | `6b33587414be65f606d588554107ae5a3a4ff9888765ad6e13059d02e9b18dcb` |
| [Lean and Lake inputs, including the formal directory prefix](verification/inputs.json) | `9055a70e5a4fa7f5b2a8413997f81a3a562a44bb391424fc4bb754b5164fec6d` |
| Sorted hash and relative path lines within the Lean project | `acbff95a89dabbcc24500a8c9fa16f5c22cef102025f14eb489d4b5a9dc7c1ea` |
| Export for the 1,264 entry queries and dependencies | `d84fd2e5a2bc12169390cfd58f29d681fef05932f628069f2b4a4f4af0ba5404` |

The Lean input digest hashes the bytes of the listed JSON map. The next row hashes lines of the form `<file digest><two spaces><path><LF>` sorted by path after removing the common directory prefix. The [bundle inventory](SHA256.json) hashes the payload files individually. It excludes itself and the repository-generated version history. Hashes check identity. They do not certify correctness or provenance by themselves.

* **A** uses the actual returned original edge set. Both real LP minima have rational witnesses, including an ordinary-cut point built at the corresponding cost. The full LP admits every integer support at its original coordinates. The infeasible branch and the preliminary exit have their own row system.
* **B** uses a graph-dependent number of uniform bits. The [two inverse identities](formal/RP/Tempo/FairBits.lean#L53) give all strings of that length. Feasibility holds for each string. The mean is compared to integer optimum. The most recent successful order comes first in the ticket list.
* **C** binds the output properties to fixed arithmetic programs and a binary implementation. The joint computation returns a forest or an infeasibility marker, an LP, and a bit count. The other program uses the prescribed bit string. The [raw LP stream](formal/RP/SF85/Wire.lean#L9) has a separate bit-time result. The decoder convention fixes both input dimensions.

The price certificate is essential data for the algorithm. A withdrawal or retirement used to bound a comparison forest is an existence statement. The input never contains an optimal forest, an LP solution or a choice of comparison grouping.

## Earlier checks retained for the unchanged mathematics

* A source-side AI review and separate nonwriting AI reviews compared the quantifiers, mathematical arguments and program interfaces. Examples of changes made during review include distinguishing trial vertices from residual prefix blocks, keeping all names of a packet in the physical test, and applying the best grouping comparison only after summation. Review of a statement's meaning is separate from the kernel's check of its type.
* A nonauthor AI check started with zero compiled objects of the local project and built 1,227 local modules under Lean 4.35.0 on macOS arm64, using a single Lean thread with network access disabled. The same machine and toolchain were used. The nine pinned public packages supplied 28,824 previously built dependency artifacts. The compiler was not bootstrapped anew. The [replay summary](verification/replay.json) identifies the dependencies and output digests. Two local object inventories matched on all 1,227 modules. Re-exporting the specified roots gave the same 305,552,776 bytes.
* [Candidate.lean](formal/Candidate.lean) prints the transitive axioms of 1,264 names. The [results](verification/axioms.json) contain only subsets of `propext`, `Classical.choice` and `Quot.sound`. There are 1,242 theorem names, 19 ordinary definitions, two inductive declarations and one opaque definition. The last of these is a [finite maximum with a proved equation](formal/RP/SF85/Limits.lean#L36). No extra assumption, proof placeholder or native-evaluation axiom appears in these answers.
* A [larger set of queries](verification/extended.json) was subsequently run on the project from the tested source archive and on the independent AI rebuild. It contains the original names and additional auxiliary lemmas. Its 8,045 entries comprise 8,023 theorems and the same 22 other declarations. Both results and raw output matched. The count identifies the queried declarations. The proof export retains its original scope. The name set, kinds, digest of the normalized replies and counts by axiom set are included.
* The Lean import environment passed `leanchecker --fresh --verbose Candidate`. The common proof export passed Nanoda 0.4.19, `leanchecker --from-export` and `leanchecker-paranoid --from-export`, including a replay from a separately packed copy. The export has 34,837 top-level declaration records in the categories in the replay summary. Nanoda reports 36,741 checked declarations under its own counting convention. The two Lean variants use the same toolchain. All three export checks have the exporter and the selected input in common. The trust assumptions include parsing, elaboration, the selected definitions, the respective kernels and the interpretation of the results.
* A previous attempt to replay a larger proof term was stopped for memory use. One induction was factored through a [general iteration lemma](formal/RP/Tempo/SyncClip.lean). The former run is not counted as a pass. Comparison of the two import environments retained all 19,148 prior public declaration types and added that helper. The results here use the revised proof.
* The local source-archive test also ran a separate input adapter on thirteen cases. Twelve exercised their applicable paths. The remaining one reached the full-branch guard. The tests included 43 checks of lifted integer supports, direct comparison of printed and decoded LPs, and rejection of two invalid text inputs. The adapter is outside the formal model. The release contains the Lean project and the rate checker. The adapter and the large proof export are retained in the separate private archives.

## Finite response rule

Section 12 proves why the piecewise tests imply the inequalities over the entire permitted rational domain. Each rectangle is split into two closed pieces until the verifier reaches an interval list. The leaf rules check the endpoints and cover, including ties, and use concavity or affinity after bounding the uncertain coefficients in the adverse direction. The [Lean interface](formal/RP/Receipt/NoMoney.lean#L36) transfers these tests to the actual status and price inputs. The [separate Python checker](verification/check_rates.py) reconstructs the six trees from the same 43 table files and uses exact fractions.

The [recomputed answers](verification/rates.json) cover 309 certified blocks, 2,256 rectangles, 3,561 interpolation intervals and 7,122 endpoint checks. The per-formula counts total 441,442. Some lower slacks are exactly zero. No tolerance was used. A negative control shortens a right endpoint in cell0024 of Raw04 by one unit on the scale 2,100,000,000,000,000. The checker rejected that copy at the interval-cover condition. This test checks the finite certificate. The implications for all histories and all graph sizes require the mathematical proof.

## Reproduction

Run from the unzipped directory containing the paper with Python 3.11 or later. The first command checks the pinned inventory, saved results and statement pointers. The second also recomputes the entire finite certificate and tries the damaged copy in a temporary directory. Neither invokes a compiler.

```sh
python3 -BI verification/verify.py
python3 -BI verification/verify.py --negative
```

For an offline run, provision the [pinned toolchain and all nine public packages](formal/README.md) in advance and disable network access separately. The following builds the source, reimports the entry point and checks the extended set. The optional fresh check replays the imported Lean declarations. The export command writes a new directory and requires its bytes to match the recorded export. These commands do not provision public dependencies themselves.

```sh
python3 -BI verification/verify.py --build
python3 -BI verification/verify.py --fresh
python3 -BI verification/verify.py --export-to replay
```

With the respective checkers on the search path, one may run the following from the newly created directory. The [configuration](verification/checked.json) sets a hard error on any unpermitted axiom. Run the checks separately to limit memory pressure.

```sh
cd replay
nanoda_bin checked.json
leanchecker --from-export signature-export.log
leanchecker-paranoid --from-export signature-export.log
```

In local serial measurements, a fresh project build with prepared dependencies took roughly 68–76 minutes and the individual kernel replays took tens of minutes. The prepared build tree used several gigabytes. Times and hashes of compiler outputs can depend on the environment. The purpose of a mismatch is to trigger investigation.

To typeset the manuscript use pdfLaTeX with the packages in its preamble, including newpx, microtype and TikZ. Run three passes with shell escape disabled in a clean directory. The PDF need not have identical bytes under a different TeX distribution. The file inventory identifies the reviewed output. No packaged script runs the enormous full-branch approximation algorithm as a benchmark.
