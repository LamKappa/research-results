# Verification of online-bin-packing/dispatch-deadlines · v1

**AI research candidate · 14 December 2026. No human proof review is claimed.**

The [16-page paper](paper.pdf) gives self-contained mathematical arguments. [Candidate.lean](formal/Candidate.lean) imports all six results and includes direct statements of strict gaps and simultaneous realizability. [Audit.lean](formal/Audit.lean) prints definitions, theorem types and 48 transitive axiom lists. All named results below refer to this version. The physical interpretation of the formal definitions is a separate semantic judgment.

## Credit and evidence

The six claims belong to `online-bin-packing/dispatch-deadlines/v1`. The [ISAAC 2026 paper](https://doi.org/10.4230/LIPIcs.ISAAC.2026.24) gave the Any-Fit and First-Fit bounds and the general 11/5 lower bound. Its Section 6 asked how Best-Fit compares with First-Fit. The talk inspired this project. The derivations draw extensively on the paper and may reflect the presentation.

A contributor recalls that **Chiang, Hon, Iwama and Yang announced the tight Best-Fit value 27/10** at the Best Paper Award Presentation in Hangzhou on 9 December 2026. The [official program](https://www.algo-door.com/isaac2026/program.html) establishes the session, time and listed paper and researchers. The source of the numerical attribution is the contributor's recollection. Knowing the value, this project derived the self-contained proof on pp. 12 and 14–15. No priority or difference from their proof is claimed. The oldest-bin tie-break is part of the present theorem. The Lean checks establish this manuscript's statements under their recorded assumptions. They establish no facts about the talk, priority or endorsement.

## The model

[OBP.Model](formal/OBP/Model.lean) has unbounded real arrival times, positive real sizes at most one, and deadlines at least the arrival time. The newest arrival is the head of the list. The tail is the earlier revealed prefix, including any preceding items with the same timestamp. A single function on all such prefixes specifies a deterministic policy. It receives no horizon or future information. Bins are newest first. A step can always open a fresh bin. Otherwise it adds the arriving occurrence to one existing record without changing the order or any earlier assignment. Closed deadline tests allow arrival at the deadline.

Physical early dispatch can be simulated internally while keeping permanent records. Each reuse must still pass the capacity and deadline tests. Conversely the assignments can be realized by dispatching at the earliest deadline. This argument on p. 2 covers voluntary openings and early departures. Greedy rules in the paper require feasible reuse and keep bins until due.

An offline solution partitions the item multiset, with a common time and sufficient capacity for each part. Occurrences of equal triples retain multiplicity. Empty parts may pad a certificate without changing its minimum. [OBP.Basic](formal/OBP/Basic.lean) proves conservation, feasibility, existence and minimality on valid inputs. The default in `opt` is unreachable there. `OBP.Online.packing` in [Seed](formal/OBP/Seed.lean) certifies the online packing and its cost. The project uses this representation directly. It has no separate implementation of a physical clock or dispatch controller.

## Statement map

Names below have the indicated namespace. The joint entry is `OBP.classification`. A ratio statement means a bin-count guarantee, with no complexity assertion.

### Theorem 1 · #opt · pp. 2, 5–8

In `OBP`, [lower](formal/OBP/Lower.lean) quantifies every rule, r < 16/7, any real additive term and any requested minimum OPT. [Gap.moves](formal/OBP/Clock.lean) instantiates actual arrivals and deadline updates. The [initial phase](formal/OBP/Seed.lean), [four outcomes](formal/OBP/Phase.lean) and [potential bounds](formal/OBP/Patterns.lean) feed [State.advance](formal/OBP/Advance.lean). `State.stop` is finite induction. [Stock](formal/OBP/Stock.lean), [Points](formal/OBP/Points.lean) and `State.close` realize the reserved bins and the final point items. The sufficient strict rounding bound avoids needing an equality for final OPT. Nonnegative times in a witness construction restrict only those witnesses.

[FF](formal/OBP/FF.lean) constructs `firstFit` and proves `firstFit_isFF`, `ff_charge` including the volume term, and `ff_upper`. [FFGroup](formal/OBP/FFGroup.lean) supplies the group calculation, using truncated loads for time-sensitive refusals and final loads for summation. [OBP.lean](formal/OBP.lean) contains `absolute` and `asymptotic` with both directions.

### Theorem 2 · #test · pp. 3–4

In `OBP.EF.Batch`, [select and Plain](formal/EF/Batch.lean) fix a pairwise comparison and require an actual rule realizing it. `simultaneous` in [Candidate](formal/Candidate.lean) equates ordinary reachable states with real runs whose windows are all the point zero. [Minima](formal/EF/Minima.lean) gives `equivalent`, `minima_characterization` and the FF/BF contrast. The volume-sensitive implication uses `equivalent` and [upper](formal/EF/Projection.lean). [Replay](formal/EF/Replay.lean) embeds a violating batch with the chosen marks. [Warm](formal/EF/Warm.lean), [Buffer](formal/EF/Buffer.lean) and [Account](formal/EF/Account.lean) formalize the auxiliary batches, exact allocation and rounding. [strict_failure](formal/EF/Criterion.lean) fixes one r above 16/7 before the additive term and growth parameters. This is a universal test over finite ordinary runs, with no assertion of a finite decision procedure.

### Theorems 3–4 and Lemma 1 · #cutoff and #classes · pp. 8–10, 13

In `OBP.EF`, [Scale](formal/EF/Scale.lean) records exposure at three sizes. [Bands](formal/EF/Bands.lean) and [Structural](formal/EF/Structural.lean) prove the group bounds and `structure_bound`. [Threshold](formal/EF/Threshold.lean) gives `threshold` and `threshold_absolute`. [Switch](formal/EF/Switch.lean) uses the paper's N = k + 8. The exact counts scale with the number of copies, with 7 times the cost minus 16 times OPT equal to 15 per copy.

[Three](formal/EF/Three.lean) and [ThreeBound](formal/EF/ThreeBound.lean) give existence and the upper bound for every deterministic tie-break. The volume term uses `classes_three`, `tests_of_three` and `two_test_bound`. [Binary](formal/EF/Binary.lean), [High](formal/EF/High.lean), [Low](formal/EF/Low.lean), [LowStock](formal/EF/LowStock.lean) and [Minimum](formal/EF/Minimum.lean) give the two repeatable examples, with costs 175 versus 76 and 15953 versus 6962. Each cutoff admits a bad tie-break. A particular tie-break need not fail. [Candidate](formal/Candidate.lean) contains `exact_micro`, `exact_three`, `minimum_classes` and the strict ratio witnesses `cutoff_gap`, `two_class_gap`.

### Theorem 5 · #ef · p. 11

In `OBP.EF`, [Rule](formal/EF/Rule.lean) compares the current minimum deadlines before insertion and [Existence](formal/EF/Existence.lean) realizes a rule. [Invariants](formal/EF/Invariants.lean) records threshold crossings. The paper keeps the larger deficit after each comparison. The formal proof uses an equivalent sum bound. [Prices](formal/EF/Prices.lean) uses the lowest price among feasible offline times for each item, [Separation](formal/EF/Separation.lean) proves disjointness of uncovered intervals within a group, and [upper](formal/EF/Upper.lean) yields 3 EF ≤ 3 OPT + 4 V. [Lower](formal/EF/Lower.lean) gives one list for all allowed ties with costs 7n+1 and 3n+1. [Sharp](formal/EF/Sharp.lean) and `exact_EF` give the exact factors.

### Theorem 6 · #bf · pp. 12, 14–15

In `OBP.BF`, [Statement](formal/BF/Statement.lean) requires the fullest feasible bin with oldest tie-break. [Weights](formal/BF/Weights.lean) proves the offline bound 17 in scaled units and the strict overload lemma. [Deficit](formal/BF/Deficit.lean) proves the rejection order and disjoint intervals. [Upper](formal/BF/Upper.lean) transfers the resulting weight estimate to marked groups. [Recursive](formal/BF/Recursive.lean) proves all nominal pattern counts and inequalities. [Wave](formal/BF/Wave.lean) and [Inventory](formal/BF/Inventory.lean) match perturbed occurrences to triples. [Jobs](formal/BF/Jobs.lean) schedules batches, proves forced choices and certifies OPT via distinct point times. [Sharp](formal/BF/Sharp.lean) contains `exists_bf`, `example_counts`, `lower` and `exact_BF`. Depth zero is also covered. The count equalities avoid natural-number subtraction by moving 1 and 11 to the other side.

## Reproduction

Use Lean 4.35.0 (commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Lake 5.0.0-src+eb6cafb, [lakefile.toml](formal/lakefile.toml) and [lake-manifest.json](formal/lake-manifest.json). The lock fixes nine public checkouts including Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Prepare these exact packages and matching artifacts or build their dependencies from the locked sources. Start with no project build outputs and no injected search paths. Do not update the manifest.

```sh
cd formal
lean --version
lake --no-cache --wfail build
lake --no-cache env lean Audit.lean
lake --no-cache env leanchecker -v BF EF OBP Candidate
lake --no-cache env leanchecker --fresh -v Candidate
```

The first build checks all 58 local modules. Audit prints types and the transitive axiom lists. The first checker command replays the specified modules. The last additionally replays the import closure from an empty kernel environment. Loading the entry alone is a shorter check that trusts previously compiled dependencies.

## Recorded checks

- Codex was used to check the arguments, write the Lean files and prepare the text. ChatGPT (GPT-6 Pro, according to the contributor) was used for the initial stock and Best-Fit derivations. A separate AI reader reconstructed the six theorems, the group lemma and both appendices from the manuscript, checked all pages and compared the formal definitions. The final entry includes explicit strict gaps for both priority counterexamples and the point-batch equivalence.
- A different AI reviewer uninvolved in implementation rebuilt the proof files in a fresh project and checked the entry points. The two reviewed builds on arm64 macOS reused the same local pinned dependencies and SDK, with network disabled for compilation. The source-side run took about 217 seconds including preparation and replay. Both runs agreed on all 62 input files, all 58 compiled module hashes and all 48 entry-point reports.
- The independent reviewer also checked all 1,173 local declarations, traversed 10,743 reachable declarations and checked 33 additional formulations. Only `propext`, `Classical.choice` and `Quot.sound` were found as axioms. No local axiom, unfinished proof or native decision shortcut is used. The additional reviewer checks are separate from the supplied proof sources.
- Both replays use the same Lean kernel implementation. The runtime, SDK and prepared dependencies remain trust assumptions. The numerical illustrations do not substitute for the general proofs. No proof of an executable real-arithmetic program, running time or randomized guarantee is claimed.
- The [build instructions](README.md) use three pdfLaTeX passes. Two clean builds on the same TeX Live 2026 installation gave the same 16-page PDF. All pages were rendered and inspected, including the two diagrams, running heads, tables and references. Other TeX installations may produce different bytes.

## Scope of this revision

The release preparation revised attribution, disclosure, licensing and documentation. The mathematical statements, arguments, tables and diagrams are unchanged. All 62 inputs under `formal/` were compared byte for byte with the previously reviewed source and the clean independent build. The formal evidence above applies to these identical inputs. No new Lean run is claimed for the editorial revision. A separate AI reader compared the revised materials with the reviewed version for credit, scope and proof preservation.

LamKappa is the release maintainer only. The [license map](LICENSE.md) covers original manuscript materials and documentation under [CC BY 4.0](licenses/CC-BY-4.0.txt), original code, Lean and configuration under [Apache-2.0](licenses/Apache-2.0.txt), and the exceptions for third-party material and the adapted page design. For non-sensitive errors use [GitHub Issues](https://github.com/LamKappa/research-results/issues). For sensitive matters, use a private channel with the maintainer or request one without disclosing any details. See [citation and reporting instructions](README.md#citation-and-reports).

## File identities

| Input | SHA-256 |
| --- | --- |
| paper.tex | `4798b2c683f0f2d76b1dc6e6f8af418b8320cce5f271b2898450239bfac40759` |
| paper.pdf | `c73991bccd4347d7391fb39d57b9c9362cbf15b461c3ef9e60f56512559652ba` |
| OBP/Model.lean | `f27c55cac917fc6b00dcb7abc821fa045b18821d352b95d118f2cebc20e7cc6e` |
| Formal inputs with formal/ prefix | `53fffb9f69afb782067cc814e534fd88524fc73e0b375d1b7597fb31b8328801` |
| Sorted checksum lines relative to formal/ | `7c6ff0e57fa50ba7daef362d309459d4d064504039cb70cb2b813b5f92dafb70` |

The first aggregate hashes the UTF-8 JSON mapping from paths to lowercase SHA-256 digests, sorted by path string with two-space indentation and one trailing LF. The second hashes lines in the same order, each a lowercase digest, two spaces, relative path and LF. Both cover the 58 library sources, Audit.lean, lean-toolchain, lakefile.toml and lake-manifest.json.
