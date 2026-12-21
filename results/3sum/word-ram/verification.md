# Verification of all-target integer 3SUM on the Word RAM

**3sum/word-ram/v1 · AI research candidate · 21 December 2026.** The claim is a deterministic short-word **Word RAM** bound, with no Real RAM instructions. [Theorem W1](paper.pdf#page=1) concerns three signed integer lists. The output fields and both worst-case bounds are tied to one execution. **No human proof review is claimed.**

[Statement in Lean](formal/Word3/Theorem.lean#L13) · [Machine rules](formal/Word3/Machine.lean#L86) · [Input and output contract](formal/Word3/Contract.lean#L18) · [Replay instructions](formal/README.md) · [38 axiom queries](formal/Word3.lean) · [Research path](research/route.md)

## What the principal declaration proves

For every fixed positive integer magnitude exponent and every fixed nonnegative integer weight exponent, [Word3.word_ram_theorem](formal/Word3/Theorem.lean#L13) supplies one finite program, one word coefficient and two positive constants. They precede the input size and all five arrays. In the same final store, for every original target occurrence, [Rows](formal/Word3/OriginalRows.lean#L18) requires the exact cardinality of a set of original position pairs, their signed sum of products, a correct zero test and either two zeros or one pair of one-based original indices. A vanishing weight sum never serves as a negative answer.

[Completion](formal/Word3/Contract.lean#L104) contains the zero-start run, literal and workspace bounds, the input range, the allocated result area and the answers. In [equation (36)](paper.pdf#page=23) the total time $T$ and writable span $s$ obey

$$
T^{10000} \le C(n+2)^{18357},\qquad s^{1000} \le C(n+2)^{1663}.
$$

[Word3.all_targets_joint](formal/Word3/AllTargets.lean#L20) supplies these finite inequalities, including at zero size. [Word3.Solves.readJoint](formal/Word3/ReadJoint.lean#L10) uses the same witnesses to obtain $O(n^{1.8357})$ time and $O(n^{1.663})$ writable words for positive sizes. [Word width](formal/Word3/RateReading.lean#L11) bounds a magnitude by a power of two with exponent proportional to the binary input-size length.

The span includes the output. It is an upper bound on simultaneously addressable workspace, with no claim of minimality. The [external charge](formal/Word3/Contract.lean#L102) adds a linear budget for supplying the padded input, zeroing the workspace and reading the result to the instruction count. This models those costs explicitly outside the internal execution. Unchanged zero words are legal. The proof does not certify a hardware implementation, empirical speed or a uniform table generator taking the magnitude exponents as input.

## Paper-to-source map

The only main theorem is [W1, TeX line 142](paper.tex#L142). All five numbered lemmas support it. The appendix establishes the placement estimate used in Lemma 5. Line numbers below are for the fixed files. An intermediate procedure can have local preconditions. The joint theorem supplies them. A separately proved reading of a fact need not itself occur in the principal proof term.

| Manuscript | Claim and evidence |
| --- | --- |
| [Lemma 1, p. 6](paper.pdf#page=6) · [TeX 516](paper.tex#L516) | [Word3.Zero.recoverPair_correct](formal/Word3/Zero.lean#L128) recovers the two zero-score sums from the unit and weighted moments. [Actual decoder](formal/Word3/ZeroRamCorrect.lean#L15) and [polynomial cost in the digit length](formal/Word3/ZeroRamCorrect.lean#L52) cover the search, including empty cells and repeated roots. [Column generation](formal/Word3/MainProduce.lean#L23) pays for the inputs to this local operation. |
| [Lemma 2, p. 9](paper.pdf#page=9) · [TeX 724](paper.tex#L724) | [Word3.Rank.selected_support](formal/Word3/Rank.lean#L48) states the support bound on a retained cell separately. The main proof uses [Word3.Rank.selected_zero](formal/Word3/Rank.lean#L42) and [Word3.Rank.live_support](formal/Word3/RankLive.lean#L45). [The dimension check](formal/Word3/Schedule.lean#L21), [candidate frequencies](formal/Word3/RankConstruction.lean#L69) and [the actual selector](formal/Word3/RankSelectionRun.lean#L29) remove the need for an input promise. |
| [Lemma 3, p. 11](paper.pdf#page=11) · [TeX 838](paper.tex#L838) | [Word3.Orbit.fixed_block](formal/Word3/OrbitFixed.lean#L53) and [Word3.Orbit.eventual_rates](formal/Word3/OrbitAsymptotic.lean#L71) give a simultaneous block, translation cover, representative cap and both crossing moments. The size-dependent map uses the [ordered scan](formal/Word3/ShiftOrder.lean#L57) and [its writer](formal/Word3/ShiftBuild.lean#L39). |
| [Lemma 4, p. 16](paper.pdf#page=16) · [TeX 1235](paper.tex#L1235) | [Word3.Probe.event_nonzero](formal/Word3/ProbeEvents.lean#L55) includes failed extensions. [Word3.Probe.correction_eq](formal/Word3/ProbeCorrect.lean#L47) and [Word3.Probe.all_cells](formal/Word3/ProbeCell.lean#L57) account for accepted contributions. [Screening](formal/Word3/ProbeStages.lean#L37) compares group lengths before the full correction. |
| [Lemma 5, p. 18](paper.pdf#page=18) · [TeX 1401](paper.tex#L1401) | [Word3.fixed_table](formal/Word3/PlacementTheorem.lean#L15) states the six-label finite decomposition separately. The operative proof uses [the same decomposition theorem](formal/Word3/ArrayPower.lean#L61). [Word3.Core.realize](formal/Word3/CoreTable.lean#L49) specializes it to rational tables, using zero padding and integer scales. [Word3.Wiring.build](formal/Word3/Wiring.lean#L26) constructs the requisite fixed data. The proof uses strict spectral comparison to absorb a fixed constant into the power. |
| [Appendix A, pp. 23–27](paper.pdf#page=23) · [TeX 1807](paper.tex#L1807) | [Word3.Price.marked](formal/Word3/Place.lean#L36) uses one placement per spectral point. [Word3.Price.polynomial_nonneg](formal/Word3/Cones.lean#L12) combines the six cones. [Word3.Price.test](formal/Word3/PriceNumeric.lean#L67) supplies the numeric test. [Word3.prices](formal/Word3/PlacementTheorem.lean#L11) establishes the required geometric laws from the imported development and local proofs. |

## Same-run checks

- **Inputs and multiplicities.** [Digit equations](formal/Word3/Carry.lean#L144), [the separate carry uniqueness statement](formal/Word3/Carry.lean#L160), [per-position sums](formal/Word3/Grouped.lean) and [the answer for each target](formal/Word3/ResolveTotals.lean#L38) include negative and repeated values. The scanned left-deletion cases and the right-deletion cases with a surviving left key are disjoint.
- **Computation and memory.** [Request rescans](formal/Word3/BatchCharge.lean#L18), [time](formal/Word3/BatchCharge.lean#L46) and [space](formal/Word3/BatchCharge.lean#L60) refer to one dense schedule. Three padded buffers are reused across tail frequencies. [Corrected columns](formal/Word3/MainProduce.lean#L67) remain live through decoding. [The writer's frame](formal/Word3/MainInvocation.lean#L47) protects earlier results.
- **Composition.** [One carry](formal/Word3/MainOne.lean#L52) advances an archive suffix. [The outer sweep](formal/Word3/MainTour.lean#L84) and [final output](formal/Word3/MainFinish.lean#L31) consume that archive. [The cold start](formal/Word3/MainBoot.lean#L43) writes a fixed scratch length. [Large sizes](formal/Word3/MainLarge.lean#L17) and [the finite fallback](formal/Word3/Wrap.lean#L77) are joined before the [unconditional existence proof](formal/Word3/AllTargets.lean#L12).

## Independent reproduction

**20 December 2026 UTC.** A non-author AI reader restated the target from the three-list problem, then prepared a new build directory. The machine was an Apple silicon Mac running macOS 15.7.4, Lean 4.35.0 and its Lake, with one Lean thread. The [pinned source procedure](formal/README.md) used a local copy of the public upstream sources. All inherited Lean search paths were cleared. The checks used the same Lean kernel implementation. No second proof assistant or separately implemented kernel was used.

| Check | Result and scope |
| --- | --- |
| Fresh build | Starting with no project or OAI build products, Lake built 924 article modules, the `Word3` root and 251 pinned OAI modules. The complete input maps matched before and after the run. |
| Dependency cache | Nine locked packages, including Mathlib, used an existing build cache. Their Git versions, source and configuration were checked. Their compiled dependencies and the toolchain itself were not rebuilt from first principles. |
| Strict root | `lake env lean -DwarningAsError=true Word3.lean` succeeded. Of the 38 printed sets, 35 contained `propext`, `Classical.choice` and `Quot.sound`. Two contained only `propext` and `Quot.sound`. One, `Word3.Ram.Run.safe`, was empty. The principal declaration uses the three standard axioms. |
| Project kernel replay | `lake env leanchecker -v Word3` covered all 925 expected modules, including the root, exactly once. Offline preparation, build, strict root check and this replay together took about 103 minutes on the review host. |
| External kernel replay | A separate `lake env leanchecker -v OAI` run replayed all 251 external modules in the selected closure. It took about 13 minutes. The two replay lists together matched the 1,176 built modules by name, with no omissions or duplicates. |
| Separate reading | An independent list-based restatement reconstructed the tape, size and weight hypotheses, original-pair sets, witness fields and charges. Its two checked implications cover the positive-size real powers and the all-size integer inequalities. It reuses the declared machine semantics and the proved theorem. |
| Other declarations | The reader checked 49 additional supporting declarations and compared the printed axiom sets with a separate traversal of the types and bodies for all 87 queried declarations. The list restatement and diagnostics were separate review checks outside the packaged source. |

[The replay summary](formal/replay.json) gives the public root reports. The import closure and the dependency set of a single proof term are different. A diagnostic traversal from `Word3.word_ram_theorem` reached 64,584 constants with origins including 893 Word3 modules and 179 OAI modules. This traversal cross-checks the axiom report. It does not by itself validate proof terms.

The three build warnings were in pinned external modules. Two report deprecated names, `Mathlib.Data.Prod.Lex` and `HasEnoughRootsOfUnity.exists_primitiveRoot`. The third flags a reference to a generated auxiliary declaration, `eval.match_1`. No Word3 module produced a build warning. Keep the versions fixed when replaying. The review found no placeholder proof or additional axiom in the checked theorem, and no dependence on native evaluation as a proof rule in the project source.

The 38 public queries include two separately proved readings, `Word3.all_targets_joint` and `Word3.Completion.deterministic`. The principal term reaches the other 35 in addition to itself. Of the 49 supplementary checks, 44 occur in its dependency graph. The separate checks for carry uniqueness, signed width, selected support, retained cells and the fixed-table formulation help compare statements. They are not additional inputs to the solver.

## Exact files

| Input | SHA-256 |
| --- | --- |
| [paper.tex](paper.tex) | `5b355934d3eb36b0f751ed37d770c78ebdc51336ea175c93b55b354e4705a3c1` |
| [paper.pdf](paper.pdf), 29 pages | `fa08747e1358581a0d48ef35cb5723ad7de006e6a2fb393068074d030e619773` |
| [Lean and Lake inputs](formal/inputs.json), 928 files | `1b7a80f56ace3abc2e0fb171af89608f8cdaea5374660b8492c3c25ac8e40293` |
| Same project, relative to the toolchain root | `c1e812c6c024e2ce9e29a358158a4b245a04a36d59285b4642eec3aa623d6d03` |
| [External file inventory](formal/oai.json) | `8d41683aa0bb01f6434d1a55c7f5e3936240fc79873bfed64a49076dfaac865f` |
| [Preparation tool](formal/prepare.py) | `e84bea0542bf3e6fbf6a2328ccc876f8befa5f201522711b6e3e1383487d9d85` |
| [Public replay summary](formal/replay.json) | `d719daaa0692732e9ff33f786396e0e94ec2883f97155ca6e24f9d8c3e38cee8` |
| [Technical record](research/route.md) | `889c850acf70fea2a494b6f134ad3ccf278d07ce99067da9a7d4e6ee3e8cf3fd` |

The two project digests cover exactly the same Lean and Lake files using [different encodings](formal/README.md). Neither covers the external library bytes, build tools or narrative. The external inventory lists the exact revision and per-file hashes. No third-party proof binary is included.

## Additional checks and limits

- **Mathematical review.** Separate AI readers examined the integer algorithm and the block, tensor and geometric arguments. They compared the corrected PDF and TeX with the formal declarations. The review checked, among other points, the order of the prepended rows, the zero displacement excluded in the averaging bound, the shared scratch buffer, the scope at small sizes, and the source of the false-pass method. The design and geometry review includes the six-cone cover, normalization of prices and the application to the actual one-block table. These were semantic reviews, without a claim that every line of prose was translated or that all modules were independently rederived.
- **Finite checks.** A separate reader reconstructed the sign checks for 190 coefficient positions in each of six cones and all 784 combinations of a mask pair and a four-position translation. The reader also checked the exact numerical margins. These checks alone establish no runtime theorem.
- **Source acquisition.** The two preparation modes were compared against the locked set. Direct retrieval of the 251 pinned public sources and the offline reading copy agreed on all 1,179 assembled files. Separate preparation tests rejected a wrong input identifier, an existing destination, a destination inside the source directory, an altered dependency list, an altered project file and an altered upstream file.
- **Presentation.** Three pdfLaTeX passes in a fresh directory from [paper.tex](paper.tex) reproduced [the PDF](paper.pdf) byte for byte with TeX Live 2026. The source and all 29 pages were checked against the series layout. An independent reader checked the rendered pages separately. PDF inspection included embedded fonts, actions, metadata, extractable text, links and cross-references. A different AI reader reviewed all 13 arrows in the [research path](research/route.md), with both light and dark previews.
- **Boundary.** No benchmark run of the asymptotic program was attempted. The source comparisons do not verify external papers' complete proofs or establish any priority, optimality or impossibility claim. The all-target adaptation discussed in the literature comparison is outside the formal theorem. The Lean proof uses no unbounded real arithmetic in the Word RAM program. The fixed construction and resource constants need not be practical. Independent AI sessions can share errors.

[Build or inspect the proof](formal/README.md) · [Credits](LICENSE.md) · [Report an error](https://github.com/LamKappa/research-results/issues). Please give the version, statement and affected step. Keep sensitive details out of public reports.
