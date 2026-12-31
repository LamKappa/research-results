# Verification of the deterministic 1.6563 bound

**AI research candidate · steiner-forests/integer-optimum/v1 · 31 December 2026**

[Result](README.md) · [Model](model.md) · [Manuscript](paper.pdf) · [Statement map](verification/theorems.md) · [Lean build](formal/README.md) · [Numerical checks](numbers/README.md) · [Credits](AI.md)

The mathematical target is the integer optimum for all prescribed pairs. The checks cover a uniform program, feasibility, the approximation and its time bound. The proof uses no information about the optimal partition as input. No human proof review is claimed for the full manuscript. No peer review, priority or practical performance is claimed.

## Scope by claim

| Claim | Statement and formal comparison | Limit |
| --- | --- | --- |
| [Theorem A](paper.tex#L141-L154) | [`R65.steiner_forest`](formal/Candidate.lean#L15) binds the program and exponent before the input. On each valid input rejection is equivalent to infeasibility. A successful answer is an acyclic set of original indices connecting every named pair and satisfies $10000 c(A)\le 16563 c(F)$ for **each** feasible $F$. | Valid list encodings, nonnegative rational costs, deterministic computation. |
| Integer minimum and zero optimum | [`R65.optimum`](formal/Candidate.lean#L30) uses the minimum additional cost with initially empty prefix. On feasible instances it gives the same inequality at an optimum, with an explicit zero-cost clause. [`R65.complete`](formal/Candidate.lean#L38) supplies the existential problem statement. | No approximation statement about an LP or a randomly sampled branch. |
| [Proposition 43](paper.tex#L7224-L7232) | [`R65.execution`](formal/RP/SF165/App/Forest.lean#L11) uses `R65.App.concrete`, the same function as Theorem A. One rational trace satisfies both polynomial charges. One five-stack computation satisfies both bit bounds including input and output. Section 26 gives the encoding, size parameters and simulation. | The formal object is a proof of a program with those properties. No solver executable, usable exponent or timing prediction is supplied. |
| Completed runs | [`C21TraceAudit.all_traces`](formal/Audit/Traces.lean#L55) gives existence and a unique decoded answer for every completed execution of the chosen program. [Input and output injectivity](formal/Audit/Traces.lean#L33) and the [raw predicate](formal/Audit/Traces.lean#L27) use the indexed lists. | Additional check outside the imported solver. It shares the basic encoding and machine relation. |
| Proof steps | The [44-entry map](verification/theorems.json) locates Theorem A, 35 lemmas and eight propositions. It gives page and line ranges, excerpt hashes and 201 references to 196 distinct reachable Lean theorems. The [proof outline](proof.md) follows their use in the proof. | Individual intermediate results are linked at the strength used. The map does not assert a literal translation of every argument or a new theorem for each illustration. |

The [independent specification](formal/Audit/C21Contract.lean#L51) checks ten interfaces. It defines paths, the paid amount, acyclicity and the control condition over the original lists. The four principal declarations also appear in the [declaration index](verification/claims.json). The [selected index](verification/signposts.json) gives individual reachability and source hashes for 130 declarations. The [proof assembly](formal/RP/SF165/App/Theorem.lean#L10) supplies the income estimate required by the conditional argument. The graph of dependencies excludes the preceding numerical approximation and price-table theorems.

## Review record

All dates below use UTC. The reviewers were AI agents. Several could share training, software and hardware. These checks cannot establish independent human judgment.

| Check | Who and when | Result and limits |
| --- | --- | --- |
| Manuscript and algorithm | Originating research agent, 31 December | Checked the reduction to the two choices, the price and time budgets, the original-edge interpretation and the complete resource statement against the frozen development. Authorship and review overlap in this row. |
| Independent mathematical comparison | Separate non-writing AI reviewers, 30–31 December | Compared the semantics, inputs, clock, transfer, payment and time proofs with the implementation. The manuscript reviewers checked sections and the full argument. Clarifications included path eligibility, mixed payments, the order of the quantifiers and the arithmetic simulation. An independent final check compared the statement map and the final manuscript. |
| Numerical verification | Separate AI reviewers, 30–31 December | Checked coverage of the price cells, exact eligibility, money tolerances, outward bounds, the 530-file correspondence and negative controls. The calculation is independent of the search for prices. It uses the proof of reduction from general instances in Sections 14–25. |
| Lean build | Proof developers and a nonauthor AI reviewer, 30 December | Both projects passed the `Candidate` check. The reviewer rebuilt every project module in a separate working tree on the same host. The review used the pinned toolchain and shared third-party caches. |
| Release replay | Nonauthor AI reviewer, 31 December | Checked 2,502 computational and license files, ran the packaged numerical checker and the six relocated Lean inspections, and repeated all declaration queries on the independently built objects. No new compilation of the unchanged main modules was needed. |

## What is charged

Section 14 computes a common response by [scanning maximum-weight closures](formal/RP/SF165/Joint/Window.lean#L15) and averaging. The [error estimate](formal/RP/SF165/Joint/Regret.lean#L61) and [simultaneous transfer](formal/RP/SF165/Joint/Transfer.lean#L56) apply to the response so obtained. The implementation does not need to return a prescribed optimum of a response LP.

The structural margin uses [`101σ + 40σ = 141σ`](formal/RP/SF165/Ledger/Remainder.lean#L53) in addition to the other terms. Here $\sigma$ is the paper's $\sigma_c$. The separate response residue is $\sigma+2.02 \times 10^{-14}$. The [combined budget](formal/Audit/Decimal.lean#L90) is less than $10^{-6}$ after the scaling and remaining errors. A historical `120_sigma` diagnostic in the replay is outside this proof. The [clock bound](formal/Audit/Decimal.lean#L69) verifies the left side of (6) on page 4. The comment referring to (17) in that inspection file uses earlier numbering. The recursion uses 1.6563 even in the computation of the clock bound.

The [price checks](numbers/README.md) cover 13 roots, 243 leaves, 1,106,446 monetary tests and 6,768 exact eligibility tests. Of the monetary values, 103,667 are strictly negative before applying the proved allowance. All meet it. The checks reject six deliberately damaged inputs. Their purpose is to test the checker at the stated boundaries. The argument that the tested regions suffice is essential.

## Rebuild and dependency checks

The main build and the independent build used Lean 4.35.0 on macOS arm64, revision `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The [lock](formal/lake-manifest.json) pins nine dependencies including mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The [main manifest](verification/main.json) includes all 2,470 project modules and the three build inputs. The [complete manifest](verification/inputs.json) adds six inspection sources. All the main files are byte-identical to the independently compiled set. The inspection sources were moved together and retain their original bytes.

The developer build had fresh records for 1,271 of the 1,357 carried modules, all 1,112 new modules and the replacement entry module. It reused 86 project modules. The independent build started without developer project objects. It reused 1,617 third-party modules and compiled another 105. The two stages covered 405 and 30 batches, with approximately 8,946 and 446 seconds of logged build time, excluding waits. The first driver stopped after one batch with its last record at a lock wait. The cause was unrecorded. The coordinator resumed the reviewer's driver. Two other recorded interruptions were during lock waits. The reviewer completed the second stage and the independent checks. All 2,470 project `.olean` and all 2,470 `.ilean` files matched byte for byte. In-memory normalization of workspace paths accounted for the differences in build traces.

The [dependency inventory](verification/scope.json) distinguishes the import closure from the constants used by the four statements. Together the four statements reach 23,210 project constants across 1,697 modules. The source index locates 17,297 of those names in 1,681 modules. At each of the four entries, the transitive axiom set is precisely `propext`, `Classical.choice` and `Quot.sound`. No new project axiom, placeholder, native-evaluation axiom, unsafe or partial definition was needed by those entries.

Two discrepancies required examination.

* **Repeated names.** The first aggregation check required equality of the immediate dependencies of all same-name auxiliaries. Three names had different private proof dependencies. All 369 occurrences of 176 repeated names passed [individual body checks](formal/Audit/CopyBodies.lean), with equal types and universe parameters within each group. None of the three differences is reachable from the four entries. Including all copies preserves the result.
* **Cached axiom lists.** The [queries](verification/axioms.json) have 2,207 empty answers among 34,093 located names. The [conservative closure](verification/closure-table.json) gives 2,203. The [16 differences](verification/closure-audit.json) concern five inductive types, ten constructors and one projection. Replaying the order of 425 declarations in the ten affected nonempty modules reproduced the effect of a temporary empty entry breaking a recursive visit. The full dependency calculation covered 49,386 project names and 22,747 external names. It stayed within the same three axioms.

On the original build, `leanchecker`, `leanchecker-paranoid` and the Rust checker `con-ron --verified` accepted the same 43,113-record export. Each accepted a short control and rejected a damaged one. The two Lean modes share a kernel. All three consume a common export. The source checks still depend on the Lean toolchain, kernel, pinned libraries and faithful encoding of the problem. The export, third-party binaries, caches and private logs are outside this release.

## Reproduction

Use the [build instructions](formal/README.md) in a writable copy. After provisioning the pinned dependencies, the commands from the release root are

~~~sh
python3 -BI verify.py
python3 -BI verify.py --numbers
python3 -BI verify.py --plan --width 2
python3 -BI verify.py --build --width 2
python3 -BI verify.py --all
~~~

The release replay used Python 3.14 on the same machine with network access denied. The numerical run took about 48 seconds, planning about 0.8 seconds and `--all` about 142 seconds. All three returned zero. After giving the single-column price data the file extension `.tsv`, the reviewer reran the numerical check in a new copy. It took 47.7 seconds and gave identical output. The price data kept the same bytes. Only the filename, the two readers' filename literals and their manifest changed in this set. The formal inputs and inspection driver were unchanged. Width two gives 528 planned stages. The original independent build used its own scheduling. The release replay reused those objects and tested the relocated inspections, driver, plain-text price data and inventories. No seed is needed. Running the default command alone checks recorded data without invoking Lean.

Use [the paper build commands](README.md#building-and-citing-the-paper) with pdfTeX 1.40.29 in TeX Live 2026. An independent AI reviewer compiled the TeX source in a clean directory. Passes two and three both produced the 97-page PDF identified below. It uses embedded fonts and Unicode mappings for large mathematical operators and extensible delimiters. Changing only the mappings preserved the body and all rendered pages. A separate filename update affected the price table reference on page 53. The [checksums](SHA256.json) cover the source release apart from that checksum file itself. Repository history maintained separately is outside this inventory.

| Object | SHA-256 |
| --- | --- |
| [TeX](paper.tex) | `f0f991d16930b9ef484e2bbe3f1c91f2a7315337423feac7985baa0133f8b7db` |
| [PDF](paper.pdf) | `a246cb0fc971791f3d12488b17c8c05b1ae20d9f956f7013593c1b8d0535c93b` |
| [Statement map](verification/theorems.json) | `fb43f2ca17859622d6ac380f8a1beacefab4215e1674e42693adf4ea16408fee` |
| [Main input manifest](verification/main.json) | `14f2494acacd03001700aeebb3f3ca17ed32d581bc3590c79997d7c4442c6be3` |
| [All formal inputs](verification/inputs.json) | `e00786f051748d6c33c44795c364469bbf4a874fa08b1e01b6abf27e216fd95a` |
