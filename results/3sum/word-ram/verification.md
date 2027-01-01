# Verification of Deterministic All-Target Integer 3SUM on the Word RAM via Rectangular Tensor Rank

**AI research candidate · 3sum/word-ram/v3 · 1 January 2027**

The algorithms use the short-word Word RAM. The separate Real RAM paper has a different input and cost model. No human proof review is claimed.

[Paper, version 3 (26 pages)](paper.pdf) · [TeX](paper.tex) · [Previous edition](https://github.com/LamKappa/research-results/blob/5f05ced9375a76e1c85ab4616e3196493d2f8fc5/results/3sum/word-ram/README.md)

This revision changes the exposition only. The statements and arguments were compared with the preceding manuscript. The Lean sources, dependencies and computational evidence are unchanged. No new Lean build is claimed.

| Current file | SHA-256 |
| --- | --- |
| `paper.tex` | `11df2a1dd65cfd33fafd57ecb459dcbb0b916a321c9f3606f4af34e03484b24a` |
| `paper.pdf` | `2c34c6f991ce74e9e528634e6665cad4629b8b85f2aa199eab2bed44308e646f` |

[B1, Theorem 1.1](paper.tex#L150) and [B2, Theorem 1.2](paper.tex#L164) are on [page 3](paper.pdf#page=3). Figure 1 and Table 1 are on pages 8 and 17. The grid equation is now (2.2). The final B1 estimates are (9.5)–(9.6) on page 23. The proof for B2 ends on page 24. The proof correspondence is on page 25.

## Earlier verification record

The checks, dates, hashes and manuscript locations below refer to [the preceding edition](https://github.com/LamKappa/research-results/blob/5f05ced9375a76e1c85ab4616e3196493d2f8fc5/results/3sum/word-ram/verification.md) or the earlier versions identified there. The new text retains the same mathematical claims.

**3sum/word-ram/v2 · AI research candidate · 31 December 2026.** The two algorithms are deterministic on the Word RAM with logarithmic words. They use no Real RAM operations. No human proof review is claimed. The main targets are B1 and B2 of the [paper](https://github.com/LamKappa/research-results/blob/5f05ced9375a76e1c85ab4616e3196493d2f8fc5/results/3sum/word-ram/paper.pdf#page=1).

[Expanded statements](formal/BOne/Concrete.lean#L17-L46) · [Main proof](formal/BOne/WordRAM.lean#L20-L24) · [Joint declaration](formal/BOne/Verification.lean#L17-L19) · [Build and replay](formal/README.md) · [Recorded scope and hashes](formal/replay.json) · [Research path](research/route.md)

## What the statements guarantee

Fix a positive integer key exponent and a nonnegative integer weight exponent. A finite program, word-length coefficient and constants are chosen before all sizes and inputs. B1 and B2 can have different programs. Their common worst-case bounds are $O(n^{1.8158})$ time and $O(n^{1.62883})$ writable words, including answers. The input capacity $n$ bounds each length separately. Integer keys and signed integer weights have the magnitude limits in Section 1.

| Paper statement | Formal declaration and scope |
| --- | --- |
| B1, three lists | [BOne.Verified.allTargets](formal/BOne/WordRAM.lean#L20) proves [OnThree](formal/BOne/Concrete.lean#L17-L30). At each original target, [Rows](formal/Word3/OriginalRows.lean#L9-L26) specifies the cardinality of the set of ordered position pairs, their signed weight-product sum, and a matching pair of one-based original indices or two zeros. Repeated keys contribute separately. The witness requirement still applies if the signed sum cancels. |
| B2, one list | [BOne.Verified.distinctPartners](formal/BOne/WordRAM.lean#L22) proves [OnSingle](formal/BOne/Concrete.lean#L32-L46) on the [compact input tape](formal/BOne/CompactTape.lean#L16). For each original target the two partners and the target are pairwise distinct. [Rows and symmetries](formal/BOne/SingleRows.lean#L12-L29) include the unordered counting identities. Symmetric weight products suffice to halve the signed sum. The global factor six concerns counts. These are readout identities, with no extra arrays of unordered answers asserted. |
| G, complete colored grid | [BOne.Verified.grid](formal/BOne/GridAll.lean#L16) uses [the order of quantifiers](formal/BOne/GridQuantifiers.lean#L23-L33) and [the standalone program](formal/BOne/GridTheorem.lean#L18-L29). For all sufficiently large primes, then all sufficiently large block multipliers, a fixed weight degree admits one stride and program for all positive aligned lengths. All [requested cells](formal/BOne/GridRows.lean#L17-L31) are written in a single run in $O(N^{1.8157961})$ time and $O(N^{1.6288231})$ writable words. The input has one length word and eight [fields per site](formal/BOne/GridTape.lean#L28-L59). The [cost](formal/BOne/GridTotal.lean#L60-L74) covers loading, clearing and readout. The source comments referring to grid equation (1) concern equation (3) in this edition. |
| R, a cited tensor bound | [Alman, Conner, Michałek and Vassilevska Williams, Theorem 1.2](https://hexagonmath.org/pdf/2612.05793v1#page=4) is the paper reference. [BOne.Verified.acute](formal/BOne/Closed.lean#L25) establishes the required [rational, acute isosceles case](formal/BOne/Acute.lean#L57-L61) in Lean. Arbitrary fields, general unequal sides and sharpness of the universal exponent are outside this verification. |
| Section 8.3, source roles | [BOne.Verified.bothLayouts](formal/BOne/Verification.lean#L15) gives [separately charged runs](formal/BOne/TwoOrders.lean#L27) of the same fixed code. Exchange the source lists and weights together and interchange the witness ports. The [score identities](formal/BOne/RoleFlip.lean#L84) and [trial checks](formal/BOne/RightScore.lean#L35) are separate lemmas. A change of bucket labels alone does not preserve the two choices of minors. |

For each main program one [finite execution](formal/Word3/Machine.lean#L86-L102) starts at zero with a bounded read-only input tape. The same final store, instruction clock and writable span supply the rows and both bounds. The program cannot inspect a budget. [Uniqueness](formal/Word3/Machine.lean#L127) holds even if the proof uses different valid bounds. [Total cost](formal/Word3/Contract.lean#L102) includes the larger three-list allowance for both versions. The finite inequalities with $n+2$ include zero capacity and the real-power estimates cover positive $n$. The [tighter three-list exponents](formal/BOne/WordRAM.lean#L29) in Section 9.4 pay for the multiple calls in Section 10.

## Proof interfaces and implementation differences

- [The geometric proof](formal/BOne/Closed.lean#L15-L34) uses [the curvature lemma](formal/BOne/BendComplete.lean#L14), spectral and geometric arguments and pinned upstream modules. [The rank interface](formal/BOne/RankToRAM.lean#L15-L50) is discharged before selecting the machines. The formal version uses integer powers with a binary length bound and [a strict rank margin](formal/BOne/Format.lean#L17-L37). Neither the tensor bound nor a fast subroutine is added as an axiom.
- [The 56 masks](formal/BOne/Seven.lean#L20-L36) enter [exact rational factors](formal/BOne/LocalMoments.lean) and [four integer comparisons](formal/BOne/MomentBounds.lean#L11-L50). The Lean code proves the upward arithmetic bounds and uses kernel reduction. The article's reviewers also recomputed the mask factors and rate inequalities independently. Tests against stricter cutoffs check the certificate, with no optimality conclusion.
- [Choosing both maps](formal/BOne/AllShifts.lean#L26), [accounting for hits](formal/BOne/LedgerRun.lean#L49) and [combining the two terms](formal/BOne/GridNet.lean#L20-L39) use the same selected data. Counted prefix trees locate accepted records by rank. The formal version uses its own fixed menu thresholds, padding and order of commuting transforms. The standalone grid and [the physical calls on layers](formal/BOne/SolveSheets.lean#L17-L34) use [the same evaluator](formal/BOne/GridProgram.lean#L18) with separate initialization and stride requirements.
- The implementation retains [four-word summaries across carry passes](formal/BOne/FindHistory.lean#L20-L40). It charges for these summaries and reuses the larger arrays. [Distinct-position correction](formal/BOne/Distinct.lean#L108) and [color trials](formal/BOne/PaintJobs.lean#L15-L19) have separate jobs. The formal wrapper budgets [two child spans and dictionary storage](formal/BOne/OuterSize.lean#L20-L52), preserves the original numbering with masks and discards unusable color pairs.

These are proofs of existence and cost for the specified outputs. No claim is made that every line of exposition is an executable instruction, that a practical program has been extracted or that one of the existing decision benchmarks has certified this release.

## What ran

The two source sets were rebuilt by non-author AI reviewers in separate directories on the same macOS arm64 machine. Each started with zero project objects and no inherited Lean search path. Both used Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, the same SDK and local copies of the nine locked public dependencies with their existing caches. The [326 separately pinned OpenAI Math modules](formal/oai.json) were compiled as part of both builds. The SDK and all of Mathlib were not rebuilt from source.

| Set and date in UTC | Independent checks |
| --- | --- |
| F01, 30–31 December 2026 | Rebuilt all 1,625 modules. Replayed 719 BOne, 580 Word3 and 326 OAI modules using the SDK's kernel checker against their imports. Reconciled the 21 printed reports on 20 names, separately checked 57 named types and their axiom sets, and restated the program and geometric targets. Ten downstream checks passed, and eight deliberate type mismatches were rejected. |
| G02, 30–31 December 2026 | Rebuilt all 1,645 modules, including every F01 source unchanged. Replayed the additional 20 modules and audited their 229 declarations. Reconciled 85 printed reports on 84 names. Additional checks covered 210 names, the raw grid tape, charged row selection and source exchange. Twenty-five downstream checks passed and seven deliberate type mismatches were rejected. |

The first versions of some downstream tests had parsing, type-inference or resource failures. Corrected test clients were run without changing the candidate. Only successful checks and intended type rejections count. One upstream compiled object differed between workspaces only in its source-path record. There were three upstream compatibility warnings, two deprecations and one generated name. [Replay instructions](formal/README.md) include the two source profiles and their hashes.

**Additional source-side checks.** A separate `leanchecker --fresh` run for `BOne.ReviewB1` replayed the combined environment from an empty kernel. A module audit covered all 40,094 effective project declarations. We checked the serialized records separately. In G02 there were 40,118 safe records and 157 compiler-generated `partial` recursive implementations. Walking the types and bodies of all safe records, including alternative declarations with the same name and recursor rules, reached 123,104 names. No unsafe or partial implementation was reached. In the corresponding F01 walk the count was 122,875. The proof dependencies used only `propext`, `Classical.choice` and `Quot.sound`, with built-in quotient primitives. Kernel replay normally skips runtime implementations. Supplementary tests rechecked 398 reachable duplicate theorem records from F01 and eight more from G02 under fresh names at trust level zero. An intentionally ill-typed control was rejected. All kernel checks share the same Lean implementation.

**Review limits.** The source AI checked the final article against the argument, machine semantics and runs. Additional non-author AI readers reviewed the mathematical chain, formal correspondence, citations, distribution and diagram. Models can share blind spots. These checks do not certify native compilation, third-party publications, human authorship or priority.

## Fixed edition

The [PDF](https://github.com/LamKappa/research-results/blob/5f05ced9375a76e1c85ab4616e3196493d2f8fc5/results/3sum/word-ram/paper.pdf) has 23 pages. The [TeX source](https://github.com/LamKappa/research-results/blob/5f05ced9375a76e1c85ab4616e3196493d2f8fc5/results/3sum/word-ram/paper.tex) was compiled in a clean directory with TeX Live 2026 and pdfLaTeX, with shell escape disabled. A second clean compilation produced the same PDF bytes. The [result page](README.md) gives the build command. The [license map](LICENSE.md) identifies the scope of reuse.

| Object | SHA-256 |
| --- | --- |
| paper.tex | `57b5d4372a3c951617a6dffd2fa21f68ce27c67d89ea62c734d7fac2c7489f56` |
| paper.pdf | `8afbcd9b421ea12522320d0d3a2c8a9c750d5096aa69ab00a32ee9af269ca634` |
| Distributed Lean and Lake inputs | `8ca0c18f9fde69e90b3c582e20ef364bbdd4e8ce48b4f0bedc7b0f87e3823efa` |
| Assembled G02 including selected external sources | `0145c635c1d741d4266d673753d8d93002888da7e8d8c1e22face88c1739f60d` |

The [replay summary](formal/replay.json) lists the exact input scopes. Logs, machine-specific paths and exploratory material are excluded. For a correction, [report the tag, claim and first affected step](https://github.com/LamKappa/research-results/issues). Keep sensitive details private.
