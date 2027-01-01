# Verification of Optimal Rules for Online Bin Packing with Dispatch Deadlines

**AI research candidate · online-bin-packing/dispatch-deadlines/v6 · 1 January 2027**

The deterministic lower bounds and the guarantees for specific packing rules retain their original scope. No human proof review is claimed.

[Paper, version 3 (21 pages)](paper.pdf) · [TeX](paper.tex) · [Previous edition](https://github.com/LamKappa/research-results/blob/9faec16e666f560c375e0f5a47dd87b61df2a8cc/results/online-bin-packing/dispatch-deadlines/README.md)

This revision changes the exposition only. The statements and arguments were compared with the preceding manuscript. The Lean sources, dependencies and computational evidence are unchanged. No new Lean build is claimed.

| Current file | SHA-256 |
| --- | --- |
| `paper.tex` | `14bcc03da9c9ee1ddf8c889f5203a1dbd92d7d393076b6f4eec586f8a9665576` |
| `paper.pdf` | `48b8f72625b46d494502e36096b1f51941a542bd52ce64767facfaa20e62669b` |

The previous Theorems 1–7 correspond to [2.1](paper.tex#L233), [3.1](paper.tex#L300), [5.1](paper.tex#L699), [5.3](paper.tex#L790), [6.1](paper.tex#L861), [7.1](paper.tex#L954) and [8.1](paper.tex#L1034). Lemma 1 is now [5.2](paper.tex#L714). The comparison of the two dispatch representations is on page 4. The established formal names and claim suffixes are unchanged.

## Earlier verification record

The checks, dates, hashes and manuscript locations below refer to [the preceding edition](https://github.com/LamKappa/research-results/blob/9faec16e666f560c375e0f5a47dd87b61df2a8cc/results/online-bin-packing/dispatch-deadlines/verification.md) or the earlier versions identified there. The new text retains the same mathematical claims.

**AI research candidate · 16 December 2026. No human proof review is claimed.**

The [19-page paper](https://github.com/LamKappa/research-results/blob/9faec16e666f560c375e0f5a47dd87b61df2a8cc/results/online-bin-packing/dispatch-deadlines/paper.pdf) on Online Bin Packing with Dispatch Deadlines (OBP-DD) and its original Lean library remain v2. [The v3 web revision](https://github.com/LamKappa/research-results/tree/f62dcdb1c6a23243b212cbc7bdf11e0bcf4ca881/results/online-bin-packing/dispatch-deadlines) fixed the display of the parameter formula. The evidence supplement `online-bin-packing/dispatch-deadlines/v4` adds a timed dispatch model, the two simulations on page 2 and [direct theorem statements](formal/Candidate/Dispatch.lean). The [build commands](#reproduction) select the additional module explicitly.

**[AI research path](research/route.md) (v5).** We checked the account against earlier records and published proofs, compared the files with v4 and reviewed both diagram themes locally. Only the route and its two entry pages changed. The README uses a plain space in the product of the coefficient and OPT to avoid a spurious comma on GitHub. The paper, Lean inputs and earlier evidence are unchanged. No new Lean run or paper build was performed for v5.

## Credit and evidence

The seven claims belong to `online-bin-packing/dispatch-deadlines/v2`. The [ISAAC 2026 paper](https://doi.org/10.4230/LIPIcs.ISAAC.2026.24) gave the Any-Fit and First-Fit bounds and the general 11/5 lower bound. The proof of Claim 11 gives the first of the two group load bounds in Section 8 of the present paper. The deadline bisection and grouping of first items follow Section 5, Algorithm 2 and Lemma 12. Section 6 of the proceedings asked how Best-Fit compares with First-Fit. The talk inspired this project. The derivations draw extensively on the paper and may reflect the presentation.

A contributor recalls that **Chiang, Hon, Iwama and Yang announced the tight Best-Fit value 27/10** at the Best Paper Award Presentation in Hangzhou on 9 December 2026. The [official program](https://www.algo-door.com/isaac2026/program.html) establishes the session, time and listed paper and researchers. The source of the numerical attribution is the contributor's recollection. Knowing the value, this project derived the self-contained proof on pp. 12 and 15–16. No priority or difference from their proof is claimed. The oldest-bin tie-break is part of the present theorem. The Lean checks establish this manuscript's statements under their recorded assumptions. They establish no facts about the talk, priority or endorsement.

## The model

[OBP.Model](formal/OBP/Model.lean) has unbounded real arrival times, positive real sizes at most one, and deadlines at least the arrival time. The newest arrival is the head of the list. The tail is the earlier revealed prefix, including any preceding items with the same timestamp. A single function on all such prefixes specifies a deterministic policy. It receives no horizon or future information. Bins are newest first. A step can always open a fresh bin. Otherwise it adds the arriving occurrence to one existing record without changing the order or any earlier assignment. Closed deadline tests allow arrival at the deadline.

An offline solution partitions the item multiset, with a common time and sufficient capacity for each part. Occurrences of equal triples retain multiplicity. Empty parts may pad a certificate without changing its minimum. [OBP.Basic](formal/OBP/Basic.lean) proves conservation, feasibility, existence and minimality on valid inputs. The default in `opt` is unreachable there. `OBP.Online.packing` in [Seed](formal/OBP/Seed.lean) certifies the online packing and its cost.

## Dispatch and causality

The [dated model](formal/Candidate/Dispatch/Model.lean) gives a rule only a valid prefix. Its response lists the trips that would occur if no more items arrived. Each trip carries a nonempty multiset of items and has a real departure time in their common window. Rows are ordered by first use, oldest first. Two rows can carry identical items and still have distinct identities.

This description lets a clock run between arrivals. For a deterministic system, take its continuation without further arrivals after each prefix. All trips strictly before the next arrival are then fixed. Conversely, follow each such response until the next arrival, process the item and use the new response. The rule receives neither the next arrival time nor a signal that the input has ended.

- **Timing.** `Persists` retains each old row's cargo. It freezes a row if either the old or the revised departure is strictly before the new arrival. This prevents both reuse and backdating. [Clock](formal/Candidate/Dispatch/Clock.lean) proves `Persists.departed` and `Rule.nonanticipation`. The dispatches through any real time depend only on the arrivals through that time. At equality the row is still live for the arrival. All equal-time arrivals precede dispatches.
- **Placement.** The policy definition requires conservation, feasible dated responses and persistence. It has no `OBP.Step` premise. [Placement](formal/Candidate/Dispatch/Placement.lean) derives that one occurrence changes exactly one surviving bin or creates one new singleton. `Rule.arrival` proves this on the live bins alone. Keeping all archive rows instead gives the [record policy](formal/Candidate/Dispatch/Erase.lean). `Agrees.count` and `Agrees.bound` preserve each prefix cost and every additive guarantee.
- **Waiting.** [Realize](formal/Candidate/Dispatch/Realize.lean) provides the converse assignment at the minimum deadline. `representation` preserves the cargo history in both directions. The new schedule may delay an early departure without changing any assignment. [Waiting](formal/Candidate/Dispatch/Waiting.lean) proves equality of the dates for rules that already wait until due. [FirstFit](formal/Candidate/Dispatch/FirstFit.lean) checks availability and capacity against the old schedule before insertion. `scan_correct` proves that this oldest-first scan is equivalent to the original First-Fit step. `firstFit_run` uses the same First-Fit for every size cap.
- **Offline benchmark.** [Offline](formal/Candidate/Dispatch/Offline.lean) starts with dated slots fixed in advance. `Loaded` assigns each occurrence immediately to a slot without changing its date. All final slots must be nonempty. `assign` reconstructs the placements from a feasible timetable. `timetable` drops empty padding in a partition certificate. The formulations have the same minimum on valid inputs by `optimum_eq` and `optimum_spec`. Counts of padded certificates can differ.
- **Transfer.** [Ratios](formal/Candidate/Dispatch/Ratios.lean) proves both directions for attainable guarantees with any real additive term. At cap one, `unit_input` recovers the unrestricted domain. At a smaller cap, the rule knows the cap and has no obligation on histories outside it. `timed_lower` fixes the rule before the smaller coefficient, additive term and requested OPT floor. `timed_upper` retains the intermediate volume bound.

The model describes deterministic decisions on finite real-time histories. The formal proofs concern bin counts. They do not certify physical hardware, executable real arithmetic, running time or randomized guarantees.

## Statement map

The [direct entry points](formal/Candidate/Dispatch.lean) are in `OBP.Paper`. Theorems 1 and 7 quantify dated policies. Theorems 2–6 and Lemma 1 retain the original selectors and cuts for rules that wait until due. `OBP.Dispatch.archive` and `OBP.Dispatch.implement` preserve unrestricted assignments and costs. On waiting schedules, `eligible_iff` and `present_iff` identify the availability and cut tests.

| Manuscript | Lean declaration | Scope |
| --- | --- | --- |
| 1 | [theorem1](formal/Candidate/Dispatch.lean#L13) | All deterministic dated rules, both First-Fit inequalities and both optimum factors. |
| 2 | [theorem2](formal/Candidate/Dispatch.lean#L32) | Three-way equivalence including the volume inequality, with a fixed strict gap on failure. |
| 3 | [theorem3](formal/Candidate/Dispatch.lean#L47) | Uniform absolute threshold and a fixed bad rule per smaller cutoff, including the strict real infimum. |
| Lemma 1 | [lemma1](formal/Candidate/Dispatch.lean#L59) | Any-Fit and the three exposure conditions alone. |
| 4 | [theorem4](formal/Candidate/Dispatch.lean#L68) | Three-class existence and volume bound for every tie-break. A bad tie-break for each single cutoff. |
| 5 | [theorem5](formal/Candidate/Dispatch.lean#L79) | Earliest-Fit with arbitrary ties, the volume bound and the two exact ratios. |
| 6 | [theorem6](formal/Candidate/Dispatch.lean#L86) | Best-Fit with oldest-bin ties, existence and both exact ratios. |
| 7 | [theorem7](formal/Candidate/Dispatch.lean#L93) | Every real cap in (0,1], both volume inequalities, a growing lower-bound family and both exact optima. |

[Exposure](formal/Candidate/Dispatch/Exposure.lean) derives the pairwise load inequality from Any-Fit. Its proof of `strict_ratio` establishes a nonempty set of finite guarantees before taking the infimum. `OBP.Dispatch.Exact` includes a First-Fit witness and characterizes the factors of every First-Fit realization. The original `OBP.all_results` and `OBP.classification` remain available. The following entries give the underlying arguments.

### Theorem 1 · #opt · pp. 2, 5–8

In `OBP`, [lower](formal/OBP/Lower.lean) quantifies every rule, r < 16/7, any real additive term and any requested minimum OPT. [Gap.moves](formal/OBP/Clock.lean) instantiates actual arrivals and deadline updates. The [initial phase](formal/OBP/Seed.lean), [four outcomes](formal/OBP/Phase.lean) and [potential bounds](formal/OBP/Patterns.lean) feed [State.advance](formal/OBP/Advance.lean). `State.stop` is finite induction. [Stock](formal/OBP/Stock.lean), [Points](formal/OBP/Points.lean) and `State.close` realize the reserved bins and the final point items. The sufficient strict rounding bound avoids needing an equality for final OPT. Nonnegative times in a witness construction restrict only those witnesses.

[FF](formal/OBP/FF.lean) constructs `firstFit` and proves `firstFit_isFF`, `ff_charge` including the volume term, and `ff_upper`. [FFGroup](formal/OBP/FFGroup.lean) supplies the group calculation, using truncated loads for time-sensitive refusals and final loads for summation. [OBP.lean](formal/OBP.lean) contains `absolute` and `asymptotic` with both directions.

### Theorem 2 · #test · pp. 3–4

In `OBP.EF.Batch`, [select and Plain](formal/EF/Batch.lean) fix a pairwise comparison and require an actual rule realizing it. `simultaneous` in [Candidate](formal/Candidate.lean) equates ordinary reachable states with real runs whose windows are all the point zero. [Minima](formal/EF/Minima.lean) gives `equivalent`, `minima_characterization` and the FF/BF contrast. The volume-sensitive implication uses `equivalent` and [upper](formal/EF/Projection.lean). [Replay](formal/EF/Replay.lean) embeds a violating batch with the chosen marks. [Warm](formal/EF/Warm.lean), [Buffer](formal/EF/Buffer.lean) and [Account](formal/EF/Account.lean) formalize the auxiliary batches, exact allocation and rounding. [strict_failure](formal/EF/Criterion.lean) fixes one r above 16/7 before the additive term and growth parameters. This is a universal test over finite ordinary runs, with no assertion of a finite decision procedure.

### Theorems 3–4 and Lemma 1 · #cutoff and #classes · pp. 8–10, 14

In `OBP.EF`, [Scale](formal/EF/Scale.lean) records exposure at three sizes. [Bands](formal/EF/Bands.lean) and [Structural](formal/EF/Structural.lean) prove the group bounds and `structure_bound`. [Threshold](formal/EF/Threshold.lean) gives `threshold` and `threshold_absolute`. [Switch](formal/EF/Switch.lean) uses the paper's N = k + 8. The exact counts scale with the number of copies, with 7 times the cost minus 16 times OPT equal to 15 per copy.

[Three](formal/EF/Three.lean) and [ThreeBound](formal/EF/ThreeBound.lean) give existence and the upper bound for every deterministic tie-break. The volume term uses `classes_three`, `tests_of_three` and `two_test_bound`. [Binary](formal/EF/Binary.lean), [High](formal/EF/High.lean), [Low](formal/EF/Low.lean), [LowStock](formal/EF/LowStock.lean) and [Minimum](formal/EF/Minimum.lean) give the two repeatable examples, with costs 175 versus 76 and 15953 versus 6962. Each cutoff admits a bad tie-break. A particular tie-break need not fail. [Candidate](formal/Candidate.lean) contains `exact_micro`, `exact_three`, `minimum_classes` and the strict ratio witnesses `cutoff_gap`, `two_class_gap`.

### Theorem 5 · #ef · p. 11

In `OBP.EF`, [Rule](formal/EF/Rule.lean) compares the current minimum deadlines before insertion and [Existence](formal/EF/Existence.lean) realizes a rule. [Invariants](formal/EF/Invariants.lean) records threshold crossings. The paper keeps the larger deficit after each comparison. The formal proof uses an equivalent sum bound. [Prices](formal/EF/Prices.lean) uses the lowest price among feasible offline times for each item, [Separation](formal/EF/Separation.lean) proves disjointness of uncovered intervals within a group, and [upper](formal/EF/Upper.lean) yields 3 EF ≤ 3 OPT + 4 V. [Lower](formal/EF/Lower.lean) gives one list for all allowed ties with costs 7n+1 and 3n+1. [Sharp](formal/EF/Sharp.lean) and `exact_EF` give the exact factors.

### Theorem 6 · #bf · pp. 12, 15–16

In `OBP.BF`, [Statement](formal/BF/Statement.lean) requires the fullest feasible bin with oldest tie-break. [Weights](formal/BF/Weights.lean) proves the offline bound 17 in scaled units and the strict overload lemma. [Deficit](formal/BF/Deficit.lean) proves the rejection order and disjoint intervals. [Upper](formal/BF/Upper.lean) transfers the resulting weight estimate to marked groups. [Recursive](formal/BF/Recursive.lean) proves all nominal pattern counts and inequalities. [Wave](formal/BF/Wave.lean) and [Inventory](formal/BF/Inventory.lean) match perturbed occurrences to triples. [Jobs](formal/BF/Jobs.lean) schedules batches, proves forced choices and certifies OPT via distinct point times. [Sharp](formal/BF/Sharp.lean) contains `exists_bf`, `example_counts`, `lower` and `exact_BF`. Depth zero is also covered. The count equalities avoid natural-number subtraction by moving 1 and 11 to the other side.

### Theorem 7 · #parametric · pp. 13, 17–18

The **parametric result for bounded item sizes** is in `OBP.Param`. Fix any real cap $0<\eta\le1$. The input promise is on **every item**, whereas the cutoff in Theorem 3 restricts the algorithm on some arrivals and permits larger ones. For $r=\max(2,\lfloor 1/\eta\rfloor)$ the ratio is $R_\eta=2+r/(r^2+r+1)$. Both notions of optimality use the original offline minimum and a fixed, unknown-length online input model.

- [Statement](formal/Param/Statement.lean) defines `Input`, `Policy`, `Policy.First`, `Upper`, `Lower` and `Exact`. Each rule may depend on the cap. The rule's step is required only on valid capped prefixes. [Policy](formal/Param/Policy.lean) completes it after the first violation. `Policy.agree` preserves all bins on every promised prefix and `Policy.packing` proves feasibility. `restrict_first` uses the single First-Fit procedure of Theorem 1 for every cap. `band_floor`, `Band.index`, `curve_unique` and `curve_formula` cover the open lower and closed upper endpoints.
- For $\eta>1/3$, [above_third](formal/OBP/Lower.lean) makes the original grid fine enough for $1/3+6q\le\eta$. It calls the grid lemma with the maximum of the requested factor and $16/7-2(\eta-1/3)$. The proof bounds opening items, stock items and the final points. It does not restrict the domain of an already established unrestricted lower bound. The upper bound uses `OBP.ff_charge`.
- For $r\ge3$ and $1/(r+1)<\eta\le1/r$, [FFLoad](formal/Param/FFLoad.lean) proves `heavy_or`, `size_bound` and `envelope`. It uses actual items through the cut for the cardinality and rejection steps. The charge can use final loads as these dominate truncated loads and each bin occurs in one group. [Upper](formal/Param/Upper.lean) proves `small_charge` and `upper`, retaining the coefficient of volume.
- [Choose](formal/Param/Choose.lean) and [Scale](formal/Param/Scale.lean) choose the stock and grid. For every integer block count, [Blocks](formal/Param/Blocks.lean) derives `copies`, `blocks` and `branches` by induction. The tiny prefix may stop at its second opening, including on its last item. Opening a new bin for a $y$ item ends its block and excludes that item from the new stock. The proof uses the bound $q<i(r-1)$ for the reuse count in this case.
- [Prices](formal/Param/Prices.lean), [Gains](formal/Param/Gains.lean) and [Outcomes](formal/Param/Outcomes.lean) prove the phase obligations. The shared iteration uses a gain of at least $\delta/2$ for the first potential and nondecrease of the second. The paper proves a strict gain for both. [Stock](formal/Param/Stock.lean) splits actual occurrences into batches, fills the remaining space on the grid and handles a final shorter batch. The formal argument uses $T(1-u)<W+(1-u)$ for the reserved bins, sufficient to bound rounding loss. The manuscript gives the equivalent ceiling count using the capacity bound.
- The shared [state](formal/OBP/State.lean) tracks the cap on the **entire prefix**, including items already sent offline. `OBP.runAdversary` instantiates the phase argument through `Gap.moves`, combines the actual online steps and offline partitions, proves finite stopping and appends distinct point arrivals. [Sharp](formal/Param/Sharp.lean) gives `small_lower`, `lower`, `parametric`, `formula` and `third`. For each fixed rule the lower bound produces a finite input for every smaller factor, real additive constant and natural OPT floor. `Exact.absolute`, `Exact.asymptotic` and `Exact.first` give both directions, including the factors for each First-Fit realization. At $\eta=1/3$ both factors equal $29/13$.

## Reproduction

Use Lean 4.35.0 (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Lake 5.0.0-src+eb6cafb, [lakefile.toml](formal/lakefile.toml) and [lake-manifest.json](formal/lake-manifest.json). The lock fixes nine public checkouts including Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Prepare these exact packages and matching artifacts or build their dependencies from the locked sources. Start with no project build outputs and no injected search paths. Do not update the manifest.

```sh
cd formal
lean --version
lake --no-cache --wfail build +Candidate.Dispatch
lake --no-cache env lean Audit.lean
lake --no-cache env lean DispatchAudit.lean
lake --no-cache env leanchecker -v BF EF OBP Param Candidate
lake --no-cache env leanchecker --fresh -v Candidate.Dispatch
```

The explicit target imports all 81 library modules. A bare `lake build` still selects the v2 library. [Audit](formal/Audit.lean) checks the original 81 roots and [DispatchAudit](formal/DispatchAudit.lean) checks 59 more. These two standalone files print definitions, types and transitive axiom lists. The first replay uses module prefixes, including all submodules under `Candidate`. The final command rechecks the full import closure from an empty kernel environment.

## What changed in v4

All 74 inputs of the previous library, including the original [entry point](formal/Candidate.lean), package configuration, dependency lock and toolchain, retain the same bytes. The only additional formal inputs are the eleven modules under `Candidate/` and `DispatchAudit.lean`. The paper, source, figures, attribution and licenses are unchanged.

## Checks on the v4 inputs

Two clean builds used the pinned SDK and separate project directories on the same arm64 macOS machine. The second was run by an AI reviewer who did not implement the proofs. Each build started with no project artifacts or inherited Lean search path, used locally prepared copies of the nine locked public dependencies and ran offline. All 86 input hashes, all 81 compiled module hashes and both audit outputs matched. The per-module replays and the full import-closure replays passed in both directories.

- A separate non-author AI reader compared the original seven theorems, Lemma 1 and their supporting statements with the printed definitions and proof sources. The recorded theorem statements cover the required quantifiers and volume terms. The three appendices support Theorems 4, 6 and 7.
- The reviewer who ran the second build reconstructed the dependencies of 1,668 project declaration entries with 1,662 distinct names. The traversal reached 11,623 declarations. For every one of the 140 audited roots the axioms were exactly `propext`, `Classical.choice` and `Quot.sound`. The project declares no extra axioms and uses no unfinished proof or native decision shortcut. Eleven Lean-generated `_unsafe_rec` implementation helpers occur in the module inventory. None is reachable from the audited roots.
- The independent reviewer also checked 17 restatements and 25 boundary and consistency checks. These include an immediate-dispatch policy, a departed bin that would pass a deadline-only test, tied arrivals, tightened deadlines, duplicate items, empty inputs, capacity and an algorithm defined only on promised histories. These auxiliary checks are separate from the supplied proofs.
- Codex was used for the v4 formalization, verification and documentation. The two runs share the Lean kernel implementation, compiler and prepared public dependencies. The full replay uses that same kernel starting from an empty environment. Separate AI reviews can share blind spots. No human proof review is claimed.
- A scratch rebuild of the original TeX with the published settings gave exactly the retained PDF. The publication files were copied unchanged. The v4 revision added no result to the article.

## Earlier scope and checks (v2)

Relative to [version 1](https://github.com/LamKappa/research-results/tree/81bd0bca0b816b0454ef6ddd2cf2f2448f24940d/results/online-bin-packing/dispatch-deadlines), version 2 keeps the title and six theorem numbers, adds Theorem 7, Figure 2 and Appendix C, and updates the statement map. The 62 previous formal input paths are all present. Of these, 52 are byte-identical, including `OBP/Model.lean`, all EF and BF modules, the toolchain specification and the dependency lock. In v2, seven lower-bound modules share lemmas or track the size promise. The other three changed inputs are the combined entry, audit and Lake configuration. The twelve new files in `Param/` prove the classification.

The public theorem statements from version 1 remain available. Some internal interfaces have changed. In v2, `State` takes a `Plan`, and the inventory arguments use that plan's fee, prices and uniform gain. The obligations for the original four outcomes and the new variable-length blocks are proved separately. Neither theorem assumes those obligations of the online algorithm.

The following checks were recorded for v2 and concern its original 74 inputs.

- A contributor relayed the conjecture for bounded sizes and the proposed blocks. ChatGPT (GPT-6 Pro according to the contributor) was used for the initial stock and Best-Fit arguments. Codex was used for the structural, Earliest-Fit and parametric proofs, writing, formalization and AI checks. A separate AI reader reviewed the mathematical arguments for both cap ranges and the integrated manuscript. No human proof review or peer review is claimed.
- Two clean builds in separate project directories used the same arm64 macOS machine, pinned SDK and local public dependency artifacts. Both ran offline with no inherited Lean search path. A separate AI reviewer uninvolved in implementation performed the second build. All 74 input files, all 70 compiled module hashes and the 81 axiom reports agreed. Both runs replayed the project modules and also used `leanchecker --fresh` on the full import closure of `Candidate`.
- The independent reviewer examined 1,427 module declaration entries, corresponding to 1,421 distinct names. The six repeated entries are matching automatically generated equations. The dependency traversal visited 11,097 declarations. Only `propext`, `Classical.choice` and `Quot.sound` occurred as axioms. The project contains no local assertion by axiom, unfinished proof or native decision shortcut.
- The reviewer also checked 33 prior and 33 additional proof statements. The additional checks include chronological prefixes restricted to valid histories, oldest-first bin order, the offline minimum over nonempty scheduled bins, cap endpoints, the earlier volume refinements and final rounding. Those auxiliary files are separate from the distributed proofs. The advertised results are in the supplied library.
- Both replays use the same Lean kernel implementation. The runtime, SDK and prepared dependencies remain trust assumptions. Separate AI reviews can share blind spots. No executable real-arithmetic procedure, running time or randomized guarantee is claimed.
- Three pdfLaTeX passes per clean build on the same TeX Live 2026 installation produced the same 19-page PDF. Each page was rendered and inspected. The review included the steps and endpoint conventions in Figure 2 and the outcomes in Table 4. Different TeX installations may produce different bytes.

LamKappa is the release maintainer only. The [license map](LICENSE.md) covers original manuscript materials and documentation under [CC BY 4.0](licenses/CC-BY-4.0.txt), original code, Lean and configuration under [Apache-2.0](licenses/Apache-2.0.txt), and the exceptions for third-party material and the adapted page design. For non-sensitive errors use [GitHub Issues](https://github.com/LamKappa/research-results/issues). For sensitive matters use an established private channel with the maintainer or request one without disclosing any details. See [citation and reporting instructions](README.md#citation-and-reports).

## File identities

| Input | SHA-256 |
| --- | --- |
| paper.tex (v2) | `1ed6614f8949dedf5cf1417b34b5f5ff49ff7607170572e40ca47542657ecb1c` |
| paper.pdf (v2) | `13566b632dca98967529393bde805d2d0d6021976b38d2fbfe8cc742f6e38ec2` |
| OBP/Model.lean | `f27c55cac917fc6b00dcb7abc821fa045b18821d352b95d118f2cebc20e7cc6e` |
| Candidate/Dispatch/Model.lean | `ab486946f6cd079b88bcd1a091bd657444fc7ed0c07504191193eaf1e555bffb` |
| Candidate/Dispatch.lean | `bb42574e9690fa0045318c16ba8c339308e3fb5ec6bc9dd9cef5da490795b5b1` |
| Formal inputs with formal/ prefix, original 74 only (v2 and v3) | `68e29c0da071a7a3a8a0380a6be4e934e2e5ebeeaaf79abfcfaeb6befbbadcc4` |
| Formal inputs with formal/ prefix, all 86 (v4) | `245d03366fa94c28ac21fb3b3c0b70e561bcc584e3fcbe797bce718b10f2d106` |
| Sorted checksum lines relative to formal/ (v4) | `4ca0f1f4fd4e131875d1b273e501006b12f7be39b3db934419565748841d49d3` |

The prefixed aggregates hash the UTF-8 JSON mapping from paths to lowercase SHA-256 digests, sorted by path with two-space indentation and one trailing LF. The relative aggregate hashes the sorted lines, each consisting of a lowercase digest, two spaces, relative path and LF. The full v4 set contains 81 library sources, two audit files and the three original configuration files. To recover the historical set, exclude the entire `Candidate/` directory and `DispatchAudit.lean`, retaining `Candidate.lean`.
