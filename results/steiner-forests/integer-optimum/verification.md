# Verification of the joint forest and LP guarantee

**AI research candidate · steiner-forests/integer-optimum/v3 · Manuscript 2.4 · 1 January 2027**

[Paper](paper.pdf) · [Theorem in Lean](formal/RP/SF165LP/Result.lean#L44-L57) · [Build instructions](formal/README.md) · [Numerical replay](numbers/README.md) · [Source and license notices](LICENSE.md)

No human proof review is claimed for the manuscript as a whole. Chang Xu has reviewed and understood the overall algorithm. His understanding of individual technical arguments may vary. The [contribution statement](AI.md) describes the roles of AI systems and the scope of the checks. The paper has not undergone peer review.

## Theorem 1.1

The [theorem on page 4](paper.pdf#page=4) concerns prescribed pairs in an undirected graph. The [model](model.md) fixes the input representation, the integer benchmark and the forest output. The algorithm uses the cost-dependent relaxation of [Section 3.2](paper.tex#L839-L912). The program writes this LP for the given input. It needs no LP solution.

|What to verify|Formal statement or proof|
|---|---|
|One forest, independent of the point chosen in the LP|[The joint guarantee](formal/RP/SF165LP/Result.lean#L17-L21) uses the original function `R65.App.concrete`. [Quality](formal/RP/SF165LP/Quality.lean#L25-L37) quantifies over every real feasible assignment after fixing its answer.|
|Original demand cuts, infeasibility and redundant edges|[Relaxation](formal/RP/SF165LP/Quality.lean#L14-L23) includes the objective identity and a rational lift. The [binary projection](formal/RP/SF165LP/Result.lean#L35-L41) holds in both directions on the entire list of edge indices.|
|Two minima, the constant and the zero case|[Ratio](formal/RP/SF165LP/Result.lean#L23-L33) and [Quality](formal/RP/SF165LP/Quality.lean#L31-L37) give rational minimizers over real domains, the cost chain and the 16563/10000 bound. [The passage to real points](formal/RP/SF165LP/RealProjection.lean#L98-L108) requires a rational point of no greater cost.|
|Finite sparse output|[The dimensions](formal/RP/SF165LP/SparSystem.lean#L55) include the variable terms of the constraints and the objective, the rows and the distinct columns. See [the combined statement](formal/RP/SF165LP/Result.lean#L44-L57) for the original columns and the exclusion of zero terms.|
|Time and output|[Forest only](formal/RP/SF165/App/Forest.lean#L11), [forest and matrix together](formal/RP/SF165LP/Print.lean#L25-L34), [every completed run](formal/RP/SF165LP/Termination.lean#L59) and [matrix printer](formal/RP/SF165LP/Result.lean#L60-L67) are distinct statements. The [independent specification](formal/Audit/SpecReview.lean#L191-L217) spells out the two accounts, termination and the bit bound.|

For the joint computation, one fixed arithmetic program admits a single trace on each valid input with both polynomial bounds. The five-stack implementation terminates, and every completed execution has the required output. Its time includes the input length, transitions and output length. Both $B$ and the actual binary length $L$ give polynomial bounds with the exponent fixed before the input. The separate writer uses a self-delimiting table code. With dimensions fixed, the same table string cannot represent two different matrices. The [two encodings](paper.tex#L9065-L9133) need not coincide. The construction has very large fixed parameters.

## What changed

Manuscript 2.4 retains the result and proof of [v2](https://github.com/LamKappa/research-results/blob/0cc504a7d45b89c26b3a8f46c750895274fa22e1/results/steiner-forests/integer-optimum/README.md). The [derivation of rational minimizers](paper.tex#L998-L1005) supports the explicit statement in Theorem 1.1. We checked the correspondence with the same formal statements. This revision did not rebuild Lean.

The [proof guide](proof.md) explains how the bound at an integer optimum becomes a pointwise bound for the new LP. It separately records [two clarifications](proof.md#scope-of-the-physical-comparison) to the physical comparison of version 1. The rate is fixed per block within a comparison. In the specified single-inside-end case the bound is to both endpoints of the first demand. The earlier applications already met both requirements. The original integer guarantee, algorithm, costs and resource bounds stand.

The [statement map](verification/theorems.md) lists the 45 numbered results, including all 44 predecessor entries and the new common comparison. The [location data](verification/theorems.json) include text hashes, pages and 234 links to formal steps, two of which identify the defining predicates. An earlier result can be used at different generality in a new argument. This map identifies hypotheses and supporting groups of declarations. Several bounds follow by combining declarations, as illustrated for [the rounding error and real budgets](proof.md#how-to-check-the-strongest-steps). The independent readers checked the manuscript against these scopes. Compilation alone cannot certify the translation from English to Lean.

The new guarantee does not concern Forest-BCR, the plain cut relaxation, or the [older LP and single-path sampler](https://github.com/LamKappa/research-results/tree/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation). See the [comparison by statement](proof.md#earlier-results-and-what-carries-over) and [references](verification/sources.md).

## Which builds were checked

All builds below used Lean 4.35.0 on the same machine with [nine pinned packages](formal/lake-manifest.json). An independent reviewer means an AI reviewer outside the implementation team. The checks share a compiler, kernel and library infrastructure.

|Stage|Sources and checks|
|---|---|
|[Integer version](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/verification.md)|An independent build compiled all 2,470 project modules from source, reusing third-party dependencies. The original [main inventory](verification/main.json) also includes three configuration files. The [base inventory](verification/base-inputs.json) adds six separate inspection files. All 2,479 inputs are byte-identical here.|
|[LP extension](verification/lp/additional.json)|Two builds compiled the 36 added modules in separate workspaces over previously checked copies of the base. One was performed by an independent reviewer. Each workspace retained all 7,410 inherited products unchanged. The 36 new `.olean` files and 36 `.ilean` files agreed byte for byte. The 36 build trace pairs differed.|
|[Independent specifications](verification/contracts.md)|The reviewer checked [Journal.lean](formal/Journal.lean) and wrote, compiled and checked [14 specifications](formal/Audit/SpecReview.lean) and [six additional checks](formal/Audit/BoundaryReview.lean). These files import the proof. They supply no hypotheses to the solver. The reviewer also checked axiom dependencies of the 466 distinct extension declarations using separate audit drivers.|
|[Additional inspections](verification/lp/checks.json)|The implementation side checked the reading entry, the two specification files and five further inspection files. The [replay record](verification/lp/replay.json) separates the independent checks from these eight results.|

The release assembles these checks. It does not claim a second clean build of all 2,506 modules or a separate kernel for the extension. The external proof-export checks described in version 1 apply to that version only. There are 2,520 Lean source files including 14 separate readers and audits. The [2,523-entry inventory](verification/inputs.json) adds the three configuration files. Its SHA-256 is `1e1683e9c4dadef67d0be91e3f24c400dc1b9046417970d61ac7620401866b7a`.

For an independent comparison of the manifests, the [proof inventory](verification/lp/inputs.json) uses paths relative to `formal/` and excludes all 13 files in `Audit/`. The full JSON inventory uses paths starting with `formal/`. A `root_lines` digest uses relative paths without that prefix, sorted by path, with a line per file containing the hexadecimal hash, two spaces, the path and LF. For [object comparisons](verification/lp/objects.json), restore the prefix `.lake/build/lib/lean/` to each key and use the same line format separately for each file type and build.

## Dependency and axiom audits

The ten entries queried in [Journal.lean](formal/Journal.lean#L20) use exactly `propext`, `Classical.choice` and `Quot.sound`. The [joint traversal](verification/lp/audit.json) covered 49,852 project names. It found 23,929 on paths from those entries, no additional axiom and no reachable unsafe or partial definition. The 263 [source-located names in the extension](verification/lp/new-declarations.json) have matching reported and recomputed axiom lists.

- The extension checks included 486 occurrences of declaration bodies. Six [compiler-generated recursion helpers](verification/lp/generated.json) carry a partial implementation flag. They are outside the proof paths.
- Across the joint project, repeated equation names can have different private splitter dependencies. The audit checked the types of 429 occurrences of 201 repeated names and followed the union of their dependencies. None of the six names with different splitter dependencies is on a proof path.
- The [earlier four roots](verification/scope.json) and the [34,093 earlier source locations](verification/claims.json) use a different reachability test. A cached query and the direct traversal differed at [16 earlier entries](verification/closure-audit.json). The [conservative lists](verification/closure-table.json) stay within the same three axioms. An unused name in the old proof can occur in the new one. The joint traversal determines that question.

## Numerical and document checks

The [arithmetic guide](numbers/README.md) identifies the archived witness, the interpolation proof and six negative controls. The earlier [reconstruction](checker/README.md) reproduced the input files byte for byte. For the v2 release, two readings of the printed price menus and subdivision strings agreed with the same [data](verification/lp/prices.json). The algorithms, rational witness and formal numerical proofs were retained. The calculation uses $141\sigma_c T$ for the structural allowance and a separate $(\sigma_c+\omega_c)Y$ for the response obtained by scanning maximum-weight closures. See [the constants](formal/Audit/SpecReview.lean#L176-L188) and [the strict bound](formal/Audit/Decimal.lean#L90-L94).

The source team and a separate AI reviewer each built the one-file TeX source in a clean directory. Both runs produced the same 114-page PDF with TeX Live 2026. The [article](paper.pdf) and [statement map](verification/theorems.md) refer to manuscript 2.4. Its equation numbers follow the sections. In particular, the clock inequality is now [equation (3.8)](paper.tex#L958-L962).

The [edition record](verification/edition.json) and [price extraction record](verification/lp/prices.json) describe the [108-page text distributed with v2](https://github.com/LamKappa/research-results/blob/0cc504a7d45b89c26b3a8f46c750895274fa22e1/results/steiner-forests/integer-optimum/paper.pdf). They remain historical records. For 2.4, the unchanged [reconstruction program](checker/README.md) read the tables in Appendix G and regenerated all three [input files](numbers/checks) byte for byte. The exact arithmetic replay, six negative controls and final budget check passed. The [asset list](verification/assets.json) binds the current files used by the reader, including the article and statement index. The [full inventory](SHA256.json) also covers the guides.

|File|SHA-256|
|---|---|
|[Source](paper.tex)|`5cb053f2120230be6359f36d05c5649d5c7e81ff577f69b2d47cec1436e727da`|
|[PDF](paper.pdf)|`4b518f33c11dbfa0c2bb51cb95b4c4a37011e7e692274cecefaf513e46249891`|
