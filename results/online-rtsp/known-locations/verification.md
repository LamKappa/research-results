# Verification of A 2.19-Competitive Algorithm for Closed Online TSP with Known Locations

**AI research candidate · online-rtsp/known-locations/v2 · 1 January 2027**

The competitive guarantee is deterministic, with locations known in advance. No human proof review is claimed.

[Paper, version 2 (57 pages)](paper.pdf) · [TeX](paper.tex) · [Previous edition](https://github.com/LamKappa/research-results/blob/ce029784e2efebfb5118b05ed28d7cecb7ed66de/results/online-rtsp/known-locations/README.md)

This revision changes the exposition only. The statements and arguments were compared with the preceding manuscript. The Lean sources, dependencies and computational evidence are unchanged. No new Lean build is claimed.

| Current file | SHA-256 |
| --- | --- |
| `paper.tex` | `6a567335f13c187fb913a2d0236784e99eb74729d278abf27622a95de9b25f48` |
| `paper.pdf` | `b9e2f73dabaa114bde0a30a0e209de8725d751912d2b26c4adae950a7e800c9a` |

[T1, Theorem 1.1](paper.tex#L182) appears on page 5. The original five lemmas are now [2.1](paper.tex#L447), [4.1](paper.tex#L790), [5.1](paper.tex#L923), [7.1](paper.tex#L1295) and [9.1](paper.tex#L1797). The [full controller](paper.tex#L2901) and its [bit cost](paper.tex#L3048) appear on pages 42–47. Appendices [A](paper.tex#L3309), [B](paper.tex#L3608) and [C](paper.tex#L3777) start on pages 48, 51 and 54. The [proof map](proof-map.md) retains the original numbering and uses the previous source for those positions.

## Earlier verification record

The checks, dates, hashes and manuscript locations below refer to [the preceding edition](https://github.com/LamKappa/research-results/blob/ce029784e2efebfb5118b05ed28d7cecb7ed66de/results/online-rtsp/known-locations/verification.md) or the earlier versions identified there. The new text retains the same mathematical claims.

**Verification · online-rtsp/known-locations/v1 · AI research candidate · 23 December 2026**

T1 is a deterministic, per-instance guarantee for closed Online Release-Time TSP (RTSP) with known locations, release times revealed online, and known nonpreemptive service times including zero. All labels and rational symmetric distances are known initially. One polynomial bit machine implements the policy. Locations first disclosed at release are outside the theorem. **No human proof review is claimed.**

[PDF](https://github.com/LamKappa/research-results/blob/ce029784e2efebfb5118b05ed28d7cecb7ed66de/results/online-rtsp/known-locations/paper.pdf) · [Source](https://github.com/LamKappa/research-results/blob/ce029784e2efebfb5118b05ed28d7cecb7ed66de/results/online-rtsp/known-locations/paper.tex) · [Model](model.md) · [Proof map and lemmas](proof-map.md) · [Restoration guide](certificates/README.md) · [Machine-readable evidence](evidence/checks.json)

## Claim and definitions

The only result asserted here is [T1 on page 1](https://github.com/LamKappa/research-results/blob/ce029784e2efebfb5118b05ed28d7cecb7ed66de/results/online-rtsp/known-locations/paper.tex#L155), with completion at most $219/100$ times the true offline optimum on each original instance. The comparison has no additive term. Section 14 gives the full algorithm and ratio. Section 15 accounts for the same run's bit cost. The five lemmas and Appendices A–C are supporting steps with their own stated hypotheses.

| In the `OnlineRTSP` namespace | What the entry does |
| --- | --- |
| [`selectedD`](formal/Candidate/SealD.lean#L7) | Defines the particular fixed policy with zero seed bits. |
| [`execution219`](formal/Candidate/SealD.lean#L9) | Proves [`DeterministicRun selectedD`](formal/Candidate/MeaningD.lean#L41). There is a single machine and a single polynomial before the quantifiers over size, data and calendar. It returns a timely, feasible closed log and compares its completion with the original optimum. |
| [`closed219`](formal/Candidate/SealD.lean#L12) | Derives the existential [`DeterministicTheorem`](formal/Candidate/Uniform.lean#L54) from that same run. |

**Scope of the shared modules.** Only `selectedD`, `execution219` and `closed219` identify the policy and establish the result of this edition. Shared modules contain target definitions, local numerical bounds and lemmas with additional hypotheses. They do not establish another algorithmic guarantee. The restored sources retain those definitions to preserve the exact checked inputs. The paper and this record assert only T1.

The [intermediate implication](formal/Candidate/MeaningD.lean#L45) requests two checks. [The local tables](formal/Candidate/ClosedPrices.lean#L12) and [the outer conjunction](formal/Candidate/ExactDWindows.lean#L10) discharge them at the fixed entry. Despite its historical name, `all_real_numbers` proves the Boolean equality `entireD = true`. It does not change the rational input model. The [comparison](formal/Candidate/MeaningD.lean#L24) permits arbitrary offline waiting through lower bounds on time, with an attained rational optimum for the input.

### What the machine is charged

For total encoded length $N$, the program receives at most $2N+1$ public buffers. Each has at most $B_N=40N+5$ bits. For a fixed polynomial $q$ bounding one call as a function of its buffer length, the proof gives the total bound

$$
(2N+1)(B_N+2q(B_N)+1).
$$

This includes the entire input and output of every call, all stack-machine steps, and one channel charge per buffer. Notices can arrive in transit. Commands starting strictly before the next interrupt remain committed. An interrupt does not stop a move or a service. At a tie all new notices are processed first. The [event channel](formal/Candidate/Interface.lean#L63) is a specified part of the model. Bit work has a separate clock from motion, waiting and service. No statement about deployment, machine latency, or the time to build the Lean proof follows from this inequality.

## Which files were tested?

| Object | SHA-256 |
| --- | --- |
| Final `paper.tex` | `b6063418bc4d1c21c3325cd6079a348e155b4647481770a3086807ea0cfbb683` |
| Final `paper.pdf`, 51 pages | `c7ac064ee1636ebd26901b0dca9f56238ec8f48f0e3d98fc73a0bfaf038c5dfe` |
| [`Candidate.lean`](formal/Candidate.lean), the build entry | `8e4420442c577ec42bf3b318056af8846176f81b80376274e67688bb9cbf4f33` |
| [`Candidate/SealD.lean`](formal/Candidate/SealD.lean), the theorem entry | `621dbc2d79706e60ee4a6fb8571f36fb9b7e87e7037c0aaa324e7fd793f3f1bd` |
| Distributed Lean and build configuration only, **2,062** paths including the `formal/` prefix | `33ecf3546b16f4d5959c94104888de5a105efbc842e6fa9fe20ff01da96cd754` |
| Complete distributed source kit, **2,073** paths under `formal/` and `certificates/` including the generator and its guide | `2ae878232d2464c32f5a72904ebac5804edb7fddbf34961bdad33d85aac186ff` |
| [`sources.json`](certificates/sources.json), the exact file mapping all **3,442** expanded inputs | `9fdef4f33bd70e9f53659d5ab056512c2aa376169c2f2e488a7e6c39121c3f6f` |
| **Expanded build input** in canonical compact JSON, paths relative to its own root | `2ccc427df3de8a3617055c1725dc29ca81689dc81fdc1d49a90564ecc0bf7640` |
| Expanded input in the same prefixed format as the distributed Lean row | `89ba682dd09a665a68430cb8d105da13748a27eaab99238172dcadf4b84c9d2e` |
| [Replay groups](evidence/replay-groups.txt), 187 lines of module names | `67e02a55771def4f9c5c7a570e87f879da5a843d4fc197e9eecb100f9dbd82f9` |

For the two distributed counts, hash the map of relative POSIX paths to lower-case file digests, sorted by key, using UTF-8 JSON with two-space indentation, no ASCII escaping and one final LF. These are different scopes. For the expanded compact identity use the same key-value pairs as in `sources.json` with no formatting spaces or final LF. See [the exact conventions](certificates/README.md). The `root_lines_sha256` entries in [checks.json](evidence/checks.json) hash the sorted root-relative file list, one lower-case digest, two spaces, path and LF per file.

**The cold build and kernel checks apply to the expanded tree.** The 2,062 directly distributed inputs measure 28,863,717 bytes. They need 1,055 `RealD`, 268 `CatalogD` and 57 `FormsD` modules generated from the retained data. After reconstruction there are 3,439 Lean files and three build files, 1,097,809,340 bytes. Every restored path and byte was compared with the frozen expanded inputs. Only this agreement connects the distribution to the earlier build. Neither small-input hash alone is a proof-build receipt.

## Reproduction

Use a clean, ordinary directory with unchanged line endings and no pre-existing build products. The source kit uses no package downloads. Have Python 3.11 or newer installed. The default path compiles [one bounded integer loop](certificates/dot16.c) locally using `cc`. For Python integers alone, add `--python` to the `build` command. No C compiler is then needed to restore sources.

### 1. Restore with a single command

From the directory of this document, choose an output directory that does not already exist.

```sh
python3 -IB certificates/restore.py build ../rtsp-proof
```

Success reports both the 2,062-file compact identity and the 3,442-file expanded identity. It also checks the complete import closure from the entry, with 51,964 direct import statements. The expected graph digest is `b7ada0e087f6520c3cb6c2fc45d3a5a2ae7053640f172079fbd7e449b1f5f349`. Only `Std` is explicitly imported outside the local modules. The [manifest](formal/lake-manifest.json) lists no third-party packages.

For independent readback and failure tests, run the following before building with Lake. The second command creates private test copies, includes another full reconstruction and uses the C path. It requires a temporary filesystem supporting symbolic links.

```sh
python3 -IB certificates/restore.py check ../rtsp-proof
python3 -IB certificates/test_restore.py
```

The input and readback checks reject unlisted files, including old compiled objects. After a build, use a new output directory for another exact source-tree check. This step tests reconstruction only.

### 2. Check the formal proof

The pinned [toolchain](formal/lean-toolchain) is [Lean 4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0), commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Use the corresponding Lake and bundled standard library, with no additional project search path. Install the toolchain beforehand for an offline check. In a clean shell, starting in this document's directory, run

```sh
kit="$PWD"
cd ../rtsp-proof
export LEAN_NUM_THREADS=1
lake --no-cache --wfail build +Candidate
```

The [configuration](formal/lakefile.toml) retains the original default target `Research`. **Use the explicit module target `+Candidate`.** A bare `lake build` does not check T1. The [entry](formal/Candidate.lean) imports the theorem module and runs sixteen queries. Inspect both declaration types, the five printed definitions and the nine transitive axiom reports. For each final theorem the axiom set must be exactly `propext`, `Classical.choice` and `Quot.sound`. A nonzero exit, skipped dependency, additional axiom or different declaration warrants investigation.

To repeat just the entry queries on the finished build, use `lake env lean -DwarningAsError=true Candidate.lean` in that tree. The [proof map](proof-map.md) gives the main places to inspect by hand.

### 3. Optional kernel replay

With the same toolchain including `leanchecker`, stay in the expanded directory in the same shell. The following reproduces the division into a fresh core and additional groups, using your own freshly built imports.

```sh
lake env leanchecker --verbose --fresh Candidate.MeaningD
python3 -IB - "$kit/evidence/replay-groups.txt" <<'PY'
from hashlib import sha256
from pathlib import Path
from subprocess import run
from sys import argv
raw = Path(argv[1]).read_bytes()
assert sha256(raw).hexdigest() == "67e02a55771def4f9c5c7a570e87f879da5a843d4fc197e9eecb100f9dbd82f9"
groups = [row.split() for row in raw.decode("ascii").splitlines()]
assert len(groups) == 187 and len({m for row in groups for m in row}) == 2468
for modules in groups:
    run(["lake", "env", "leanchecker", "--verbose", *modules], check=True)
PY
```

The core contains 970 modules with the execution, comparison and resource argument subject to two finite checks. The additional 2,468 include the tables and the final discharge of those prerequisites. The top-level `Candidate.lean` adds no declarations. A replay of the core alone would leave both prerequisites unresolved.

## Evidence and limits

| Check | Operator and date (UTC) | Evidence | Scope limit |
| --- | --- | --- | --- |
| End-to-end review | Source research AI, 23 Dec 2026 | Checked the final mathematical claim, actual command sequence, cost transfers, bit machine, proof data and source version. | No claim of human peer review or discovery priority. |
| Independent mathematical review | Non-author AI, 23 Dec | Checked T1, the five lemmas, all three appendices and the revisions against the expanded declarations. It separately decoded all ordinary action records and ordered combinations and recomputed the first-group coefficient tests. | The reviewer knew the proposed result. These checks are not an independent formal proof of the prose. |
| Independent source rebuild | Non-author AI, 22 Dec | Started without local build objects. In 217 successive groups it built each local dependency from the pinned source, reusing only earlier products from that run. The last group restored the precise entry. Checked the 16 queries and 1,237,316 local transitive import records. | The final group was incremental. The full clean build is the sequence of groups. |
| Supplemental kernel checks | Source-side AI, 22–23 Dec | Stock `leanchecker` checked a fresh 970-module core and replayed 2,468 other modules in 187 batches with pinned imports. All 3,438 declaration-bearing submodules are accounted for. | Shared Lean kernel and toolchain. This was not a single fresh-environment replay of the entire project. |
| Proof-kit reproduction | Source and separate non-author AI, 23 Dec | Independently restored all 3,442 files from an isolated copy, compared them byte for byte with the frozen originals, and checked the archive, dependency graph, inputs before and after, and negative cases. The source side also regenerated every file using Python integers alone. | This distribution check reused the matching historical proof evidence. No new multi-hour Lean build was performed for the compact layout. |
| Provenance and presentation | Source and non-author AI, 23 Dec | Separate review of the [technical history](research/route.md), links into the proof and both diagram themes. The source side inspected all 51 rendered pages, verified PDF links and metadata, and rebuilt the PDF from the single TeX input in a clean directory with identical bytes. | The PDF contains the exposition. The formal statements and their derivations are in Lean. |

The local declaration audit counted 644,710 distinct names in 644,755 stored occurrences. The 45 repeated records were checked for equal types, universe parameters and proof bodies. The 141 compiler-generated recursive implementation helpers were outside the theorem's dependency closure. Starting at `closed219`, traversal reached 638,396 local names in 3,365 modules. The audit found no added local axioms, missing theorem bodies or skipped logical proofs. In [Obligations](formal/Candidate/Obligations.lean#L44), `admit` is an ordinary function deciding which service is eligible. Its definition has a body.

### Finite checks

* **Ordinary list.** Six trees have 55,028 leaves including two corner leaves and 276,332 ordinary action records. The coverage test checks closed boxes and the actual lookup rule. The independent decoding checked the records and split structure.
* **First group.** Twenty initial rectangles split into 201 leaves and 220 direction programs. The independent arithmetic check recomputed 687,425 coefficient signs of 27,497 polynomials. A deliberately corrupted exit certificate was rejected.
* **Outer decisions.** The 38 bands contain 3,622 leaves, 6,094 regimes and 6,142 menus. The 43,168 ordered combinations have 313,937 terms. The checks cover an ordered subset along the selected path, including the empty order. The independent decoding checked structure, field values and admissibility. The universal numerical proof is in Lean.
* **Checks for damage.** The bundled full test rejected 13 invalid cases and compared 80 native evaluations with exact Python arithmetic. The separate reader tested 12 additional failures including case-only path changes, replacement imports and corrupted generated files, and compared 1,223 arithmetic outputs in 193 further cases. These are checks of the release mechanism, separate from the mathematical proof.

### Resource planning

* **Source restoration.** Allow 2 GiB of writable space, with more if retaining a second tree. On macOS arm64 with Python 3.14.4 and Apple clang 17 the accelerated restoration took about 74–78 seconds. The source-side pure Python run took about 37 minutes. These are observations on the test host.
* **Compilation.** The independent build used Lean 4.35.0 on macOS arm64 and a single job queue. Total active build time was about 11 h 51 min, spanning about 13 h 33 min. A readback counted about 3.93 GiB in sources, configuration, compiled modules, indexes, generated C, setup records and traces. Reserve additional space for the SDK, temporary files, memory pressure and any second build. A working allowance of 10 GiB beyond the installed toolchain is a planning estimate. Peak memory was not measured.
* **Replay.** The fresh core took about 7 min 26 s. The remaining kernel batches took about 10 h 50 min. The [group list](evidence/replay-groups.txt) specifies the exact modules. The replay commands above are a portable recipe for that division. Historical checks used an isolated build environment with pinned imports.

The trust boundary includes the correctness of the mathematical model, its correspondence to the real scheduling problem, the Lean kernel and standard library, and the local toolchain and host. Restoration hashes detect version mismatch relative to the pinned list. Formal checking of the resulting terms is what connects them to the policy. The checks do not establish the safety of arbitrary modifications.

For the same-model literature comparison on **zero-service** inputs, see [Bampis et al., Section 3](https://arxiv.org/html/2210.14722v3#S3), [Algorithm 1 and Theorem 3](https://arxiv.org/html/2210.14722v3#S4) and [Section 8](https://arxiv.org/html/2210.14722v3#S8). Their general-metric $3/2$ algorithm enumerates orders. The polynomial-time comparison here is with the closed $5/2$ baseline in Section 8. The positive-service guarantee is part of this edition's T1.

[Paper build and citation](README.md) · [AI contributions](AI.md) · [Rights and reuse](LICENSE.md)
