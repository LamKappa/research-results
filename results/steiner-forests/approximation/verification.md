# Verification of A 1.67835-Approximation for Steiner Forest

**AI research candidate · steiner-forests/approximation/v4 · 1 January 2027**

The single-path sampler is compared in expectation with the integer optimum. The deterministic guarantee uses this paper’s LP. No human proof review is claimed.

[Paper, version 4 (77 pages)](paper.pdf) · [TeX](paper.tex) · [Previous edition](https://github.com/LamKappa/research-results/blob/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation/README.md)

This revision changes the exposition only. The statements and arguments were compared with the preceding manuscript. The Lean sources, dependencies and computational evidence are unchanged. No new Lean build is claimed.

| Current file | SHA-256 |
| --- | --- |
| `paper.tex` | `8561f1b07a52703e693daaf49305490adcff70ce835496b9a692341549028197` |
| `paper.pdf` | `7bea1e9fb0b342301c3fe90e6d75a96f734324beca9b1fc4364e727ad903c01c` |

## How to locate a proof

[Theorems A, B and C](paper.pdf#page=5) keep the identifiers from v3. The [proof map](verification/theorems.md) uses those identifiers and directs readers to the 26 statements in the revised manuscript. Its [machine-readable index](verification/claims.json) uses the current page and TeX line numbers. The four [supplementary proofs](verification/bridges.json) refer to [Lemma 2](paper.tex#L573) and [Lemma 21](paper.tex#L4125). Their Lean locations are unchanged.

The [original run record](https://github.com/LamKappa/research-results/blob/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation/verification/replay.json) concerns v3. Its [local copy](verification/replay.json) retains the v3 paper, layout, claim-map hashes and all build results. Only the checksum for the supplementary index tracks the revised paper locations, as required by the unchanged [checker](verification/verify.py). The [original index](https://github.com/LamKappa/research-results/blob/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation/verification/bridges.json) is still available.

## Earlier verification record

The checks, dates, hashes and manuscript locations below refer to [the preceding edition](https://github.com/LamKappa/research-results/blob/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation/verification.md) or the earlier versions identified there. The new text retains the same mathematical claims.

**AI research candidate · v3 · 22 December 2026**

No human proof review is claimed for the complete manuscript. The [contribution statement](AI.md) describes the mathematical questions Chang Xu examined. The record below separates scope checks, paper review, source builds, proofs replayed from compiled data and the numerical tests. These checks do not establish peer review or priority.

## Scope by claim

The [statement map](https://github.com/LamKappa/research-results/blob/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation/verification/theorems.md) links all three main theorems, three propositions and twenty lemmas to their proof locations. The [machine-readable map](https://github.com/LamKappa/research-results/blob/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation/verification/claims.json) includes 431 references to 388 distinct names. Four of these are structure fields. The map also cites the proofs constructing the relevant structures. Definitions and fields describe the interfaces. Each conclusion uses a chain of named statements.

| Statement | Evidence and interpretation | Boundary |
| --- | --- | --- |
| [A. Deterministic approximation and LP](verification/theorems.md#thm-forest) | [The combined inequality](formal/RP/SF167/Ratio.lean#L9) treats original edge indices, all feasible integer supports and both real LP objectives. Both optima have rational witnesses. The two short branches and the full support LP have the required behavior. | The rows can depend on edge costs. The ordinary bound is compared in value. To obtain an ordinary-cut witness we may raise zero-cost coordinates to one. |
| [B. One path of decisions](verification/theorems.md#thm-random) | The [bijection](formal/RP/SF167/SyncCoins.lean#L50) accounts for every seed and the [sum of costs](formal/RP/SF167/Sparse.lean#L62) is over the complete integer interval. Each feasible input gives a feasible forest on every seed. Infeasibility and zero optimum have separate clauses. | The mean uses the integer optimum. Seeds have exactly the prescribed length. No assumptions about a physical source of bits enter the proof. |
| [C. Program and size bounds](verification/theorems.md#thm-resources) | The [graph-only run and sampler](formal/RP/SF167/SyncFinal.lean#L71) bind the outputs before charging the [same execution](formal/RP/SF167/SyncBoth.lean#L29) at two rates. The five-stack model includes I/O. The [raw writer](formal/RP/SF167/SyncResults.lean#L77) uses the actual LP and its [prefix code](formal/RP/SF167/Wire.lean#L32). The [output bound](formal/RP/SF167/Envelope.lean#L84) is on bits in that stream. | The time result concerns the defined programs and typed inputs. It gives no bound on LP optimization or parsing an arbitrary text format. Some Lean definitions are noncomputable. No full run of the very large recursion is claimed. |

### Two details of the correspondence

For Lemma 2 the [universal estimator](formal/RP/SF167/UniformBound.lean#L44) uses the exposure vector scaled by the refund cap. The public [slot lemma](formal/RP/SF167/Execution.lean#L58) is written in a context that also supplies the two node inequalities. Its proof needs only the bound on refunds from that context. Combine [union cost](formal/RP/SF167/Pooling.lean#L37), [survivor accounting](formal/RP/SF167/Pooling.lean#L75) and [cancellation](formal/RP/SF167/Pooling.lean#L84) with the residual-cost assumption, then sum the slots. Thus the estimator argument does not presuppose the node inequalities.

For Lemma 21, the [rank field](formal/RP/SF167/Designated.lean#L81) bounds the claim space. A separate [compression](formal/RP/SF167/Columns.lean#L13) bounds the number of output coordinates by the dimension of that space. It preserves every zero of the original map. The [measurement](formal/RP/SF167/Measurement.lean#L14) and [one-owner construction](formal/RP/SF167/OwnerShadow.lean#L54) use this property. In the latter the projection onto the owner's names comes before the restriction to the chosen coordinates. All other unit vectors therefore map to zero. The final [support bound](formal/RP/SF167/RankSupport.lean#L49) applies to this same choice, including the two-crossing implication.

The [additional entry](formal/RP/SF167/PaperLinks.lean) gives the combined statements directly. For Lemma 2, see [one slot](formal/RP/SF167/PaperLinks.lean#L171) and [all slots](formal/RP/SF167/PaperLinks.lean#L191). For Lemma 21, see [the projected construction](formal/RP/SF167/PaperLinks.lean#L17) and [the common measurement](formal/RP/SF167/PaperLinks.lean#L104). These [four declarations](https://github.com/LamKappa/research-results/blob/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation/verification/bridges.json) are supplementary to the main statement map. The formal program uses rational computation. The paper also uses continuous descriptions of finite sums and box bounds. Where the domain of an auxiliary comparison can be enlarged to arbitrary real prices, the formal algorithm needs only its rational instances. The two real LP minima in A are stated explicitly.

## Fixed files

| Object | SHA-256 |
| --- | --- |
| [74-page paper](https://github.com/LamKappa/research-results/blob/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation/paper.pdf) | `71b3ad6e4490630248ff6652d7d5a07c7945456121ff9d8106b350549e9a23ac` |
| [LaTeX](https://github.com/LamKappa/research-results/blob/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation/paper.tex) | `5392f2914a25641980a108e460bac148b23105ed600c473fd9379f9c91a6ef49` |
| [Claim map](https://github.com/LamKappa/research-results/blob/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation/verification/claims.json) | `f5572b9255330df4f2f322c6da84fd0f0e05130fa5da1bf889ffe6d8de4ed242` |
| [Main proof inventory](verification/inputs.json) | `2c0cf77083284c90cfad549821ded6a947d51c4a5f60c7f645084ee45a4eac11` |
| Main inventory relative to the formal directory | `b58adf86411053f3db4b9bde07aa99c4053a60d8857ae469f72b972661292a20` |
| [Both proof entries](verification/edition.json) | `f59839af981a6bfdfbded2585128d91835f075ae23369a7aefc569bb8868b8f0` |
| Both entries relative to the formal directory | `9b9d290f9e917661d2046da7fda487b438d901c4c21317493c61cb5ba2a804a7` |
| [Numerical evidence](verification/rates.json) | `7067cae7f34ed803ba62b9d3db56d199dfa59cee980918ca6fc84d1e8968998e` |

Each proof inventory is a sorted two-space-indented UTF-8 JSON object with one final newline. Each key starts with `formal/`. Each relative digest hashes sorted lines with the file digest, two spaces, the path without that prefix and a newline. The [payload inventory](https://github.com/LamKappa/research-results/blob/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation/SHA256.json) lists the other files including the evidence itself. It excludes its own digest and any repository-generated change log. Digests identify bytes. They do not prove correctness.

The [scope record](model.md) retains the sections on the instance, objective, lower bounds and information from [v2](https://github.com/LamKappa/research-results/blob/77fa7772679fcedd2fc99e06db03e2ba60dafd66/results/steiner-forests/approximation/model.md) byte for byte. The final section now describes the common computational model. The [results page](README.md#resource-bounds-in-v3) lists the bounds for each edition. The verification script pins the revised model checksum. The `receipt_reader` field in the [run record](https://github.com/LamKappa/research-results/blob/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation/verification/replay.json) identifies that script. The formal inputs, mathematical checks and recorded build and replay results are unchanged. A [source change list](verification/changes.json) distinguishes identical files, modified files and paths specific to v3.

## Mathematical review

The drafting AI checked the original formulation, final algorithm, proof dependencies, exact certificates and statement correspondence. A separate AI reader rederived the main interfaces, including growth and replay, the lifted graph, simultaneous refunds, shared physical paths, owner grouping, the LP, sampling and resource proofs. A second reader independently examined the new price response, the two-period payments and the continuous extension from the numerical data. Both reviewed the changes against the final TeX and PDF. Neither wrote the arguments under review.

The reviews prompted clarifications about the owner already in a group at closure, the special measurement used for a double crossing, two cross-references, optional claims, vertex locations and working storage during the cycle scan. The second review compared all 26 numbered statements and 104 numbered equations across the manuscript revisions. Their mathematical content did not change. The [version-specific review summaries](https://github.com/LamKappa/research-results/blob/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation/verification/replay.json) distinguish the reviewed snapshots from independent formal replays. The readers used related AI systems and could share blind spots.

## Numerical verification

The [certificate guide](verification/rates/README.md) describes the two input files and the traversal. Six trees give 4,811 leaves and 24,049 applicable state vectors. At every split the closed tests include the common endpoint. The [formal leaf implication](formal/RP/SF167/Certificate.lean#L54) and [tree enclosure](formal/RP/SF167/CoverTable.lean#L20) cover all rational queries in the stated domain. The bridge from a failed public price test to an arbitrary comparison forest is proved in Sections 13–15. The input streams never encode the comparison forest.

* The aggregate integer checker made 1,137,189 tests with exact arithmetic and conservative directed rounding. A separate parser and direct calculation made 4,885,148 tests, including 1,111 equalities and 70 interior prices at the lower hinge of the relief term. A slope expansion checked 13,391,968 unmerged inequalities. These counts use different groupings and must be read separately.
* The lookup comparison checked 61,938 public responses, including the outer caps, and rejected eleven invalid calls. The writer reproduced all 378 numerical Lean files byte for byte. They include a plan list, 376 files of proved subtrees and the assembly file.
* An AI reviewer wrote an additional rational calculation from the formulas and rechecked all 4,811 boxes, covering 1,403,002 inequalities and breakpoints in that counting convention. This separate review did not use the price search program.
* An earlier auxiliary reader accepted certain malformed representations, including trailing null data and a floating-point switch. The corrected reader checks field types, consumes the entire input and distinguishes the end of the stream from data. The final two-column format adds consecutive node IDs. Removing the IDs exactly recovers the previously checked stream. The [recorded results](verification/rates.json) include eleven rejected damaged copies. In particular, adding one grid unit to the first amount at node 7,746 violates the first early inequality at a strict interior point. The original data and every generated formal source stayed unchanged through these reader revisions.

The arithmetic is deterministic and uses no random seed or numerical tolerance. The JSON results record the minima as exact fractions. No checker in the proof calls an optimization engine.

## Lean and trust

The [Lean project](formal/README.md) pins Lean 4.35.0, toolchain revision `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and [nine dependency revisions](formal/lake-manifest.json), including mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The build environment used macOS 15.7.4 on arm64. All project modules are supplied as source.

The author-side build passed with warnings treated as errors. During dependency reduction, a general positive-error lemma lost an indirect import. Adding the explicit Mathlib Archimedean import fixed the error before the final input was frozen. The main inventory includes the full reachable import list from [Candidate](formal/Candidate.lean) and the three configuration inputs. The [edition list](verification/edition.json) adds the stand-alone [combination proofs](formal/RP/SF167/PaperLinks.lean). A build tool that tracks only the entry point and part of a library would miss the other proof files.

[The 9,420 queries](verification/declarations.json) include 9,402 declarations of theorem kind in Lean, 15 definitions, two structures and one opaque definition. The theorem count includes generated projections. This is a count of named, source-located queries. Private results can be checked through the proof terms that use them. The [opaque value](formal/RP/SF167/Limits.lean#L36) has an explicit defining body and an equality in its subtype. Every [axiom answer](verification/axioms.json) is a subset of `propext`, `Classical.choice` and `Quot.sound`. The queries contain no `sorryAx`, added mathematical axiom or trust in native evaluation of the numerical tests.

### Scope of the main proof

We inspected two exports made with Lean4Export 3.1.0. Their [top-level records](verification/export.json) and [six-entry subset](verification/main.json) are separated because some of the cited lemmas give useful additional interfaces.

* The full file has 9,420 requested declarations plus dependencies. Its SHA-256 is `7ce37607f0759fc458188c93c91de69cecab9593ec23e9f6d8000706116ca598`.
* The smaller file starts with the combined mathematical result, the LP size and storage statements, the prefix code, the program theorem and the finite mean over seeds. Its SHA-256 is `3a37f56f4d281c5b79ab45afa02b114e20112a32f6c425715d4c1e5a1605fda5`. It contains all 2,227 checked numerical subtrees and 7,944 names from the index, including 351 of the 388 direct references in the statement map. [The other 37 references](verification/main.json) include supplementary results, alternative entry points and separate specializations. A proof may use the underlying construction directly.

An inspection of declaration names and axiom sets measures reachability and identity. To check the proof terms, one must replay a proof file or recheck declarations. Multiple checkers reading the same file still share the exporter. All methods depend on the interpretation of the formal definitions.

### Reading the axiom sets

[The query log](verification/axioms.json) records Lean's answers with each list sorted. We also traced references through the type and body of each named constant, including all the constructors of each inductive type. The [separate reader](verification/dependencies.py) works on the exported file. It follows projections to their structures, retains recursor rules and treats an entire inductive block as one record. Every one of the 45,249 records is reachable from the 9,420 entries. The block count and the 47,192 declaration names differ because one inductive block can introduce several constants.

There is [one difference](verification/dependencies.json) between the printed sets and this conservative traversal. The [query for `Tickets.Good.size`](formal/Candidate.lean#L9323) reports `propext` and `Quot.sound`. The [structure](formal/RP/Ticket/Screen.lean#L12) has a subset field. A path through its constructor `Tickets.Good.mk`, the finite-set instance `Finset.instSetLike` and its supporting proofs reaches `Classical.choice`. Querying the constructor directly or exporting the projection on its own confirms the extra reference. The recorded answers retain the original sets. The conservative sets for **all** entries stay within the three stated axioms. This comparison concerns syntactic references, which can include mathematically unnecessary dependencies.

The source-side traversal of kernel constants and the Python traversal of the export give the same 9,420 conservative axiom sets. They also agree, for each of the six selected entries, on the identities of the reachable queried declarations and the numbers of mapped Lean names and numerical blocks. The standalone reader checks neither definitional equality nor the meaning of a theorem.

### Independent project build

The [run record](https://github.com/LamKappa/research-results/blob/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation/verification/replay.json) separates two entries. A third AI reader, independent of the proof implementation, started with zero compiled project modules and built all 1,372 modules of the main entry. The same reader checked the statements against the fixed manuscript and the inputs against the recorded dependency revisions. The build, live queries and selected type checks passed. All 1,372 compiled main-entry objects were byte-identical to those on the author side. The separate entry imports 627 of those modules. It was checked as an addition to the reader's own build. The main sources and configuration stayed byte-identical.

On the author side, the additional module was also compiled in a new workspace with its 627 imported project modules built from source. All 627 shared project objects matched byte for byte. For the extra module, a direct compiler call and the package build gave different object files. Repeating the compilation with and without the package name in the setup reproduced each file exactly. The exported proof terms and all four printed answers matched. The two stages used the same installed toolchain and precompiled public dependencies on the same machine. An offline path override supplied them locally with the original manifest. This evidence does not include rebuilding the compiler or public libraries from independently fetched sources.

Three early attempts to index declarations required repairs. Source indices supplied 8,526 locations. Another 894 field projections were located in the environment. The indexer also encountered 52 repeated compiler-generated equation or simplification names in different modules. None was a query. A syntax error during the indexer repair was corrected before the successful run. The project metadata also lists 109 generated recursion helpers marked partial. None occurred in the main query closure or either proof export.

The main paper reports 9,420 axiom queries. The additional module contributes four, so the two-entry live check asks 9,424 questions. Each of the four additional results uses the three standard axioms. The two-entry source inventory covers 1,373 Lean files and three configuration files. Counts from the two dependency closures overlap and cannot be added.

### Proof replay results

| Input | Check | Observed result |
| --- | --- | --- |
| Compiled main entry | Lean's fresh import replay of `Candidate` | Accepted in a fresh kernel environment |
| Main export | `leanchecker`, `leanchecker-paranoid`, `con-ron --verified` | Each accepted the file. The Rust checker reported 45,249 records. |
| [Combination proofs](https://github.com/LamKappa/research-results/blob/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation/verification/bridges.json) | Check against the compiled imports, then replay the four-entry export with those three tools and the bundled Nanoda | Accepted. The file has 18,877 records and 20,081 declaration names. |
| Limited main export, 9,131 roots | Bundled Nanoda, with a larger stack | Accepted 42,200 declaration names. The two omitted dependency families are described below. |

The separate four-entry export has SHA-256 `988262acbae0a1bce1218431d84ca16ae81bf193d6513236c7342cdac0932c40`. Its checkers read the same file. The two Lean variants share a kernel. The Rust implementations provide further checks but share the export step. The names in a dependency closure include library declarations. The statement map counts manuscript claims separately.

### Replaying a projection

As a control, we exported only [the size field](formal/RP/Ticket/Screen.lean#L14) and its dependencies. The original file had 2,071 records. Both Lean checkers, `con-ron` and Nanoda accepted it. In a separate copy we set just the last theorem's value to its type, replacing expression 130895 with 130887. The two Lean checkers and `con-ron` reported a type mismatch at `Tickets.Good.size`. Nanoda stopped at a definitional-equality assertion. This tests one malformed proof body. It gives no general guarantee about the checkers.

### Nanoda limits

The bundled Nanoda 0.4.19 run on the **full main export** was stopped under memory pressure. The operating system recorded a peak footprint of 38,679,670,624 bytes on a 24 GiB host. We obtained no verdict. A separate diagnostic build with progress messages pointed to [the known-pair estimate](formal/RP/SF167/MixedPrices.lean#L83). A new export without the queries depending on that estimate had 9,178 entries. Its two runs stopped on stack exhaustion. The diagnostic trace for this file reached an auxiliary proof in [the table assembly](formal/RP/SF167/PriceTable.lean#L1492). Diagnostic runs carry no verification credit.

For a separate run, we omitted every query whose syntactic dependency graph reaches either `R67.Price.mixed_known` or `R67.Price.Tables.certified`. We asked the original exporter to start from the other 9,131 query names with all their dependencies. No omitted declaration was assumed as an axiom. This file contains all 2,227 numerical subtree proofs, 295 of the mapped Lean names and only one of the six selected entry points, `R67.Wire.table_sep`. This limited run cannot certify A, B or C on its own.

## Reproduction

Use Python 3.11 or later from the directory containing the paper. No network calls are required by the inventory or arithmetic checks. The first command compares digests, declaration locations, manuscript pointers and saved records. The second additionally reconstructs the 378 data files, reruns the arithmetic and tries the damaged copies.

~~~sh
python3 -BI verification/verify.py
python3 -BI verification/verify.py --negative
~~~

Use [the pinned toolchain and dependency instructions](formal/README.md) in a new working copy. Provision all dependencies before an offline run. The build helper limits the number of simultaneous chains of modules. A clean run can take hours. Allow several gigabytes for the build. The second command below queries the current objects only. The third replays the compiled main entry from a fresh environment. It replays the four further proofs against their imports. If using these commands separately, first finish a build with the same source files.

~~~sh
python3 -BI verification/verify.py --build --width 2
python3 -BI verification/verify.py --existing
python3 -BI verification/verify.py --existing --fresh
~~~

To repeat the exports with the pinned tools, use two unused directories. The first receives the full main export and a file for the four additional declarations. The second receives the six-entry export. The command requires a platform with room for the full list of roots in a command-line invocation. It checks each exported file against its recorded digest. A different export digest requires investigation before using the archived replay evidence.

~~~sh
python3 -BI verification/verify.py --existing --export-to replay --main-export-to six
~~~

The dependency walk reads the full export with Python. It can be done on a machine without a Lean installation. The second command below repeats the name and axiom inspection of the smaller file.

~~~sh
python3 -BI verification/dependencies.py replay/signature-export.log
python3 -BI verification/inspect_export.py six/main-export.log --main
~~~

Run the following serially with the checkers from the pinned toolchain. The two Lean variants use Lean's kernel. The bundled Rust checker runs with its built-in pins and one worker. No alternate axioms or replacement proofs are supplied.

~~~sh
leanchecker --from-export replay/signature-export.log
leanchecker-paranoid --from-export replay/signature-export.log
con-ron --verified --jobs=1 --progress=25 replay/signature-export.log
leanchecker --from-export replay/links-export.log
leanchecker-paranoid --from-export replay/links-export.log
con-ron --verified --jobs=1 replay/links-export.log
~~~

For the four-entry export, Nanoda needs a configuration that points to `links-export.log`. The default `checked.json` points to the main export. The following commands extract the separate configuration from the saved run record and check the same four-entry file.

~~~sh
python3 -BI - <<'PY'
import json
from pathlib import Path
record = json.loads(Path("verification/replay.json").read_bytes())
config = record["supplement"]["nanoda_configuration"]
with Path("replay/links-checked.json").open("x", encoding="utf-8") as out:
    out.write(json.dumps(config, sort_keys=True, indent=2) + "\n")
PY
(cd replay && ulimit -S -s 61440 && nanoda_bin links-checked.json)
~~~

### Supplementary checks

The single-field comparison can be repeated in the `formal` directory. Use an unused filename in the directory above it. The last command checks the whole file for that projection.

~~~sh
cd formal
printf '%s\n' 'import Candidate' '#print axioms Tickets.Good' \
  '#print axioms Tickets.Good.size' '#print axioms Tickets.Good.mk' |
  lake --no-cache env lean --stdin
lake --no-cache env leanexport Candidate -- Tickets.Good.size > ../projection.log
cd ..
con-ron --verified --jobs=1 projection.log
~~~

To repeat the rejection test, use this optional control on the projection export. It works on a temporary copy and checks both file digests before invoking the four programs. The intentional type error should produce three type-mismatch reports and one Nanoda assertion failure on the recorded toolchain.

~~~sh
python3 -BI - <<'PY'
import hashlib, json, subprocess, tempfile
from pathlib import Path

log = json.loads(Path("verification/replay.json").read_bytes())["projection_control"]
good = Path("projection.log").read_bytes()
if hashlib.sha256(good).hexdigest() != log["original"]["file_sha256"]:
    raise SystemExit("Different projection export")
head, last, end = good.rsplit(b"\n", 2)
bad = b"\n".join((head, last.replace(b'"value":130895', b'"value":130887'), end))
if hashlib.sha256(bad).hexdigest() != log["negative_control"]["file_sha256"]:
    raise SystemExit("Different control file")

with tempfile.TemporaryDirectory(dir=".") as folder:
    here = Path(folder)
    (here / "signature-export.log").write_bytes(bad)
    cfg = json.loads(Path("verification/checked.json").read_bytes())
    cfg["pp_declars"] = ["Tickets.Good.size"]
    (here / "checked.json").write_text(json.dumps(cfg), encoding="utf-8")
    for name, run in log["negative_control"]["runs"].items():
        result = subprocess.run(run["cmd"], cwd=here, capture_output=True, text=True)
        text = result.stdout + result.stderr
        marker = "self.def_eq" if name == "nanoda_bin" else "type mismatch"
        if result.returncode != run["status"] or marker not in text:
            raise SystemExit("Unexpected result from " + name)
        print(name, "rejected the control", result.returncode)
PY
~~~

The optional Nanoda check below uses only the [recorded subset](verification/dependencies.json). It requires the compiled project and the full export. The [configuration](verification/checked.json) limits axioms to the three listed above. For this smaller file only the display list is changed. The stack setting is local to a subshell and may need adjustment on other platforms. We do not recommend running Nanoda on the full export on a memory-constrained machine.

~~~sh
python3 -BI verification/dependencies.py replay/signature-export.log --nanoda-to limited
(cd limited && ulimit -S -s 61440 && nanoda_bin checked.json)
~~~

### Paper

Build the [manuscript](https://github.com/LamKappa/research-results/blob/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation/paper.tex) with three passes of pdfLaTeX in a separate clean directory, following [the build notes](README.md#building-and-citing-the-paper). All figures are native TikZ. The source-side review covered every page at the supplied PDF digest, including dense equations and label positions. Fonts, line breaks and binary PDF bytes can depend on the TeX distribution. The [rights and attribution notice](LICENSE.md) identifies reused work.
