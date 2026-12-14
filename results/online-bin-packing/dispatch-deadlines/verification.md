# Verification of online-bin-packing/dispatch-deadlines · v3

**AI research candidate · 14 December 2026. No human proof review is claimed.**

**Web display update (v3).** This revision fixes the display of the parameter formula. Cite v2 for the unchanged paper and Lean proofs. Theorem 7 was added in v2. The build and replay results below are from v2.

For Online Bin Packing with Dispatch Deadlines (OBP-DD), the [19-page paper](paper.pdf) gives self-contained mathematical arguments. [Candidate.lean](formal/Candidate.lean) imports all seven results and includes direct statements of strict gaps and simultaneous realizability. [Audit.lean](formal/Audit.lean) prints definitions, theorem types and 81 transitive axiom lists. All named results below refer to this version. The physical interpretation of the formal definitions is a separate semantic judgment.

## Credit and evidence

The seven claims belong to `online-bin-packing/dispatch-deadlines/v2`. The [ISAAC 2026 paper](https://doi.org/10.4230/LIPIcs.ISAAC.2026.24) gave the Any-Fit and First-Fit bounds and the general 11/5 lower bound. The proof of Claim 11 gives the first of the two group load bounds in Section 8 of the present paper. The deadline bisection and grouping of first items follow Section 5, Algorithm 2 and Lemma 12. Section 6 of the proceedings asked how Best-Fit compares with First-Fit. The talk inspired this project. The derivations draw extensively on the paper and may reflect the presentation.

A contributor recalls that **Chiang, Hon, Iwama and Yang announced the tight Best-Fit value 27/10** at the Best Paper Award Presentation in Hangzhou on 9 December 2026. The [official program](https://www.algo-door.com/isaac2026/program.html) establishes the session, time and listed paper and researchers. The source of the numerical attribution is the contributor's recollection. Knowing the value, this project derived the self-contained proof on pp. 12 and 15–16. No priority or difference from their proof is claimed. The oldest-bin tie-break is part of the present theorem. The Lean checks establish this manuscript's statements under their recorded assumptions. They establish no facts about the talk, priority or endorsement.

## The model

[OBP.Model](formal/OBP/Model.lean) has unbounded real arrival times, positive real sizes at most one, and deadlines at least the arrival time. The newest arrival is the head of the list. The tail is the earlier revealed prefix, including any preceding items with the same timestamp. A single function on all such prefixes specifies a deterministic policy. It receives no horizon or future information. Bins are newest first. A step can always open a fresh bin. Otherwise it adds the arriving occurrence to one existing record without changing the order or any earlier assignment. Closed deadline tests allow arrival at the deadline.

Physical early dispatch can be simulated internally while keeping permanent records. Each reuse must still pass the capacity and deadline tests. Conversely the assignments can be realized by dispatching at the earliest deadline. This argument on p. 2 covers voluntary openings and early departures. Greedy rules in the paper require feasible reuse and keep bins until due.

An offline solution partitions the item multiset, with a common time and sufficient capacity for each part. Occurrences of equal triples retain multiplicity. Empty parts may pad a certificate without changing its minimum. [OBP.Basic](formal/OBP/Basic.lean) proves conservation, feasibility, existence and minimality on valid inputs. The default in `opt` is unreachable there. `OBP.Online.packing` in [Seed](formal/OBP/Seed.lean) certifies the online packing and its cost. The project uses this representation directly. It has no separate implementation of a physical clock or dispatch controller.

## Statement map

Names below have the indicated namespace. The joint entry `OBP.all_results` collects the seven main ratio statements. The original `OBP.classification` is retained. For precise equivalences, strict gaps and the volume refinements, use the additional declarations below. A ratio statement means a bin-count guarantee, with no complexity assertion.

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

The new **parametric result for bounded item sizes** is in `OBP.Param`. Fix any real cap $0<\eta\le1$. The input promise is on **every item**, whereas the cutoff in Theorem 3 restricts the algorithm on some arrivals and permits larger ones. For $r=\max(2,\lfloor 1/\eta\rfloor)$ the ratio is $R_\eta=2+r/(r^2+r+1)$. Both notions of optimality use the original offline minimum and a fixed, unknown-length online input model.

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
lake --no-cache --wfail build
lake --no-cache env lean Audit.lean
lake --no-cache env leanchecker -v BF EF OBP Param Candidate
lake --no-cache env leanchecker --fresh -v Candidate
```

The first build checks all 70 local modules. Audit prints types and the transitive axiom lists. The first checker command replays the specified modules. The last additionally replays the import closure from an empty kernel environment. Loading the entry alone is a shorter check that trusts previously compiled dependencies.

## Scope of version 2

Relative to [version 1](https://github.com/LamKappa/research-results/tree/81bd0bca0b816b0454ef6ddd2cf2f2448f24940d/results/online-bin-packing/dispatch-deadlines), this revision keeps the title and six theorem numbers, adds Theorem 7, Figure 2 and Appendix C, and updates the statement map. The 62 previous formal input paths are all present. Of these, 52 are byte-identical, including `OBP/Model.lean`, all EF and BF modules, the toolchain specification and the dependency lock. Seven lower-bound modules now share lemmas or track the size promise. The other three changed inputs are the combined entry, audit and Lake configuration. The twelve new files in `Param/` prove the classification.

The public theorem statements from version 1 remain available. Some internal interfaces have changed. In particular, `State` now takes a `Plan`, and the inventory arguments use that plan's fee, prices and uniform gain. The obligations for the original four outcomes and the new variable-length blocks are proved separately. Neither theorem assumes those obligations of the online algorithm.

## Recorded checks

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
| paper.tex | `1ed6614f8949dedf5cf1417b34b5f5ff49ff7607170572e40ca47542657ecb1c` |
| paper.pdf | `13566b632dca98967529393bde805d2d0d6021976b38d2fbfe8cc742f6e38ec2` |
| OBP/Model.lean | `f27c55cac917fc6b00dcb7abc821fa045b18821d352b95d118f2cebc20e7cc6e` |
| Formal inputs with formal/ prefix | `68e29c0da071a7a3a8a0380a6be4e934e2e5ebeeaaf79abfcfaeb6befbbadcc4` |
| Sorted checksum lines relative to formal/ | `fe063e6d2158b7c9de0f000cccc16175ed6131964bbffb68d6d86a37f63ebf41` |

The first aggregate hashes the UTF-8 JSON mapping from paths to lowercase SHA-256 digests, sorted by path string with two-space indentation and one trailing LF. The second hashes lines in the same order, each a lowercase digest, two spaces, relative path and LF. Both cover the 70 library sources, Audit.lean, lean-toolchain, lakefile.toml and lake-manifest.json.
