# Real RAM verification for Real 3SUM · 3sum/real-ram/v1

**Real RAM · AI research candidate · 14 December 2026.** No human proof review is claimed. The claims concern exact, unit-cost real addition, subtraction and comparison, with short integer control and addresses. Each doubling is charged. The analysis permits polynomial-bit-length coefficients in real registers. It supplies no matching bound for an $O(\log n)$-bit Word RAM or a model charging by coefficient length.

[Paper](paper.pdf) · [TeX](paper.tex) · [Lean build and checker commands](formal/README.md) · [Per-file hashes](formal/SHA256SUMS.txt)

## Checked objects

| Version 1 object | Bytes or count | SHA-256 |
| --- | ---: | --- |
| `paper.tex` | 65,025 bytes | `190d2383d5faf9bcdd1245add73d1342818029320904f1e7099063ad83beb40c` |
| `paper.pdf` | 275,314 bytes, 18 pages | `dbf8d489f641c3a5dabdf15c20498f8e642e2bcd64096158a062db73066ba74a` |
| Lean project inputs | 174 files, 686,010 bytes | `036086b243d1a3b207dd82919c6399692fa51f9f40ec253877d863e630f14cd3` |
| `formal/SHA256SUMS.txt` | 174 sorted lines | `b26ccf869302d29a41a79ece82b3de941bba35633328f606331eaa0119d21128` |
| `formal/lake-manifest.json` | 9 pinned Git dependencies | `7ed0bee10486626cc3521c421abccffcb1b99c48d371a1087db6d41e0194bded` |
| `formal/RealT4.lean` | 7 entry checks | `e3309d50779aa918d71a1761b33028acf2ef9dc5722a392e545b601690297561` |

The project digest covers the 171 reachable Lean files, `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. It excludes documentation, build outputs and dependency contents. Each checksum line uses the file hash, two spaces, the path relative to `formal/` and LF. To reproduce both digests from the directory containing this document, start with a fresh copy and use Python 3.

```sh
python3 - <<'PY'
from pathlib import Path
import hashlib, json
def sha(data):
    return hashlib.sha256(data).hexdigest()
root = Path("formal")
files = sorted(p for p in root.rglob("*") if p.is_file() and ".lake" not in p.parts
               and (p.suffix == ".lean" or p.name in
                    {"lean-toolchain", "lakefile.toml", "lake-manifest.json"}))
assert len(files) == 174
items = {p.as_posix(): sha(p.read_bytes()) for p in files}
payload = json.dumps(items, sort_keys=True, indent=2, ensure_ascii=False) + "\n"
lines = "".join(items[name] + "  " + name[7:] + "\n" for name in sorted(items))
assert lines.encode() == (root / "SHA256SUMS.txt").read_bytes()
print(sha(payload.encode()), sha(lines.encode()))
PY
```

## What the formal statements say

All names are relative to the `RealT4` namespace. The entry file imports [Main](formal/RealT4/Main.lean). A size bound and the original list or lists are the data. No sorted representation, schedule of pivots, witness, volume or cost bound is supplied by the caller. The size bound is an arbitrary natural number. Programs and constants are fixed before it and the input values. See [Input](formal/RealT4/Input.lean), [Single](formal/RealT4/Single.lean) and [Claims](formal/RealT4/Claims.lean).

| Paper location | Entry declaration | Guarantee on the additive Real RAM |
| --- | --- | --- |
| R, pp. 1, 7–9, 15–17 | `real_three_sum_las_vegas` | `Fresh.bound Random.program Within Correct`. On every bit stream the output contains a correct record for each target, in order. The per-input expected time is $n^{3/2}\exp(O(\sqrt{\log n}))$. |
| D, pp. 1, 7–8, 10–17 | `real_three_sum_deterministic` | `EndToEnd.WorstCase (Schedule.init Det.program) Within Correct`. The same target semantics hold with worst-case time $n^{5/3}\exp(O(\sqrt{\log n}))$. |
| S, pp. 1, 15–17, random | `real_three_sum_single_las_vegas` | `Fresh.bound Random.singleProgram Single DistinctCorrect`. Each third position is answered with two other original indices summing with it to zero, or a correct negative flag. It inherits R. |
| S, pp. 1, 15–17, fixed | `real_three_sum_single_deterministic` | `EndToEnd.WorstCase (Schedule.init Det.singleProgram) Single DistinctCorrect`. Pairwise distinct original positions and D's worst-case guarantee. |
| P, pp. 3–5 | `AP.physical` | For all `RawOK` lists and any positive real scale, `Phys.start AP.multiply` constructs the complete ordered product at the returned pointer, with the stated time and storage budget. |
| Output, pp. 1, 15 | `target_iff`, `distinct_iff` | At each valid position a true flag is equivalent to existence, and its actual pair is a witness. These two implications use the correctness predicates established for the returned list by the four program theorems. |

For three lists the test is $A[i]+B[j]=C[k]$. For a single list the three indices must be pairwise distinct. Input lengths may differ and may be zero. Repetitions, negative values and zero are included. A negative answer is exactly `(false,0,0)` and implies that no valid pair exists. No ordering of equal values or uniqueness of witnesses is assumed.

### Same execution, output and cost

- **Program and store.** [RAM](formal/RealT4/RAM.lean) defines a finite instruction language. `Runs.exact` connects a checked budget to its interpreter. [PhysicalRun](formal/RealT4/PhysicalRun.lean) proves `Machine.Phys.from_empty` for loading, executing, keeping short values in range, allocation and the returned pointer. [Materialize](formal/RealT4/Materialize.lean) reads that pointer. The charge is $16s+1$ for $s$ answers. The time counters and proof trajectories are unavailable to the executing program.
- **Prescribed entries.** [Prescribed](formal/RealT4/Prescribed.lean) proves `AP.prescribed` and `AP.read_prescribed`. [PhysicalAP](formal/RealT4/PhysicalAP.lean) proves that the same output is represented in the store. Each list length, name, weight magnitude and the positive bucket count $K$ are at most $2^u$. Bucket numbers are below $K$. Repeated contributions add with sign. With $m$ input records and $q$ requests, the budget is $300000(1+m+KqS(q)^5)(u+1)^2$ plus $11+4q+6|Y|+8|X|$ for loading. It covers biasing and decoding all positions, including unused digits. The returned list contains all $Kq$ requested integers. P ends with a list in memory. The 3SUM endpoints additionally account for writing the final answers.
- **Counting.** [JoinCompiler](formal/RealT4/JoinCompiler.lean) and [WindowCount](formal/RealT4/WindowCount.lean) assemble actual batches with multiplicity. [PairIdentity](formal/RealT4/PairIdentity.lean) and [PairCompiler](formal/RealT4/PairCompiler.lean) handle ordered close pairs. Equations (12) and (15) separate the two endpoints. This keeps one anchor per record. The paper's general batching rule requires public index lists enumerable in polylogarithmic time. Lean verifies the concrete forms and their use.
- **R.** [Trial](formal/RealT4/Trial.lean) proves the contraction including rejection. [Pricing](formal/RealT4/Pricing.lean) proves the mean budget. A proposal uses a modulus strictly above the current mass, so the acceptance probability can equal one half. The allowance for finishing rounds can exceed the actual number on a direct return. Every unneeded round in that allowance is an upper bound only. Empty factor lists and a zero scale are handled directly.
- **D.** [Threshold](formal/RealT4/Threshold.lean) checks the guarded choice of scale. [HeavyPoint](formal/RealT4/HeavyPoint.lean), [Bridge](formal/RealT4/Bridge.lean) and [Endpoints](formal/RealT4/Endpoints.lean) cover ties, full-cell gap checks and the two virtual endpoint tests. [Iterate](formal/RealT4/Iterate.lean) bounds the number of rounds and recovers the actual witness. `Det.report_end` separates readout from the iteration count. This allows the supplementary checkers to replay the proof without unfolding the large loop count during the final projection.
- **S.** [Colour](formal/RealT4/Colour.lean) separates three original indices using two bit positions. [PaintPrice](formal/RealT4/PaintPrice.lean) accounts for all $24H^2$ role assignments and reuse of the same tape. The direct returns also contribute genuine reports. Costs add by linearity of expectation.

### Finite bounds and their interpretation

Put $\ell(n)=\lfloor\log_2 n\rfloor$ for $n>0$, $\ell(0)=0$, $H=6(1+\lfloor\ell(n)/6\rfloor)+1$ and $S(n)=2^{1+\lfloor\sqrt{\ell(n)}\rfloor}$. For each fixed input write $T(z)$ for the entire randomized run cost on prefix $z$ and $T_{\rm det}$ for the deterministic run cost. For suitable fixed constants $b,w$ for the respective programs, the two bounds of Section 12 are

$$
\left(\sum_{z\in\{0,1\}^{D_0}} T(z)\right)^2
\le 2^{2D_0}(n+1)^3 S(n)^b,\qquad
T_{\rm det}^3\le(n+1)^5 S(n)^b,\qquad D_0=64H^2 .
$$

Every path has a polynomial bound $2^{(\ell(n)+2)w}$ on cost, the allocation counter and short magnitudes. Real registers are exempt from this magnitude bound. The driver consumes exactly $D_0$ sequential tosses. [FreshBits](formal/RealT4/FreshBits.lean) and [Drive](formal/RealT4/Drive.lean) include writes and the extra $(4H+4)64H+1$ ticks of random input control. [Flip](formal/RealT4/Flip.lean) relates prefixes to tapes by a permutation. `Fresh.same_run` fixes the whole outcome, including cost, for any two streams sharing a prefix. The hardware assumption is an independent fair bit at unit cost. Thus all prefixes have probability $2^{-D_0}$. The square in (23) is outside the sum, bounding the square of the expected cost.

**Paper-level steps.** Section 12 interprets the fixed-arity pointer operations by a constant number of Real RAM instructions per tick, including control and stack costs. It translates the fair-bit assumption to uniform prefix probabilities and converts the finite inequalities into asymptotic bounds. The formal claims do not verify a hardware entropy source, a compiler to physical CPU instructions, or every sentence and historical comparison in the paper. Classical reasoning in the proofs supplies no choice operation to the instruction language.

## Checks on the fixed version

All runs below were performed on 14 December 2026, on one arm64 Mac running macOS 15.7.4. The SDK was Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, with Lake 5.0.0-src+eb6cafb. Mathlib was fixed at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The [manifest](formal/lake-manifest.json) gives the origins and commits of all nine external packages. Use the [rebuild instructions](formal/README.md). Each run started with a fresh project build directory and home directory, no inherited Lean search path, networking disabled for the Lake processes and `LEAN_NUM_THREADS=1`. No instance sampling was used.

| Check | Result on this version | Extent of independence |
| --- | --- | --- |
| Source-side AI review | Reconstructed the proof from raw lists to output, including the input guards, probability calculation, both costs and the short-word simulation. Checked the cited model comparisons in Section 2. | The reviewing system also developed the results. |
| Separate AI reading of the paper | A nonauthor AI reader rederived P, R, D and S from the manuscript and examined all 18 final pages. The final text includes the cost of enumerating the public index ranges. | Read the manuscript independently of the Lean implementation. No human review. |
| Separate AI check of semantic alignment | A nonauthor AI reviewer compared the four program endpoints, the product and pointwise statements with the final paper and the pinned code. The review covered exact charges for input, real scaling, draws, output and the conservative early-return allowance. | Also performed the independent build below. The reviewers belong to the same model family and can share blind spots. |
| First project build | All 171 project modules built and replayed. Types, bodies and transitive axioms checked for 58 selected declarations. About 299 s for the build and 223 s for kernel replay. | Installed SDK and local copies of precompiled external packages. |
| Independent AI rebuild | All 171 project modules freshly built and replayed once each. A separate audit examined 27 declarations including the seven entry checks. About 335 s for the build and 248 s for replay. | Same host, SDK and dependency revisions. Separate project directory and package copies. |
| Rebuild of the imported external modules | Started with the installed SDK and local Git sources at the nine locked commits. Built 1,017 reachable external Lean modules in 26 batches, then all 171 project modules and the 58-declaration audit. Project build and kernel replay took about 322 s and 236 s, excluding the dependency build. | No precompiled project or external Lean objects were present at checkout. Module names from the earlier import graph determined the batch order. No SDK rebuild, live network retrieval or cross-machine test. |

All three project builds and kernel replays exited successfully. The 171 project `.olean` files matched byte for byte across all three builds. The complete build directories differ in Lake trace records. Among the tracked dependency artifacts, the source rebuild changed four usage entries in the editor reference index `Mathlib/Tactic/NormNum/Ineq.ilean`. Its declarations and direct imports matched, as did the external `.olean` files. The checks used the same [input hashes](formal/SHA256SUMS.txt).

**Trust boundary.** The seven entry checks and all selected declaration audits reported only `propext`, `Classical.choice` and `Quot.sound` as transitive axioms. The project source check found no proof holes, added axioms or native decision proofs. The ordinary `leanchecker` module replay runs the Lean kernel with imported dependencies. An additional export of the seven named roots and their proof dependencies was checked separately.

The tested export used `lean4export` format 3.1.0. Its 83,699,214 bytes had SHA-256 `49f4e5bc9feb04efe76a7ad94af38cd1762ec58418269d9436e0e2ba189c0b84`. Re-exporting after building the imported libraries from source gave identical bytes. All seven named theorems were present. The export declared exactly the three axioms above. The [optional commands](formal/README.md) passed on this input. Make sure the SDK's executable directory is on the command path. With the pinned toolchain selected, one way to expose the bundled checkers in a POSIX shell is `export PATH="$(lean --print-prefix)/bin:$PATH"`. Some installations provide only the basic Lean and Lake launchers.

<details>
<summary>Additional declarations checked in the two source audits</summary>

The seven entry checks are sufficient to display the public statements. The extra audits used the following selections, with the `RealT4.` prefix omitted. Each also checked the seven entries above. To inspect an individual declaration after building, put `import RealT4`, `#check RealT4.Det.step_ok`, `#print RealT4.Det.step_ok` and `#print axioms RealT4.Det.step_ok` on separate lines in a temporary `Audit.lean` file. Substitute the desired full name, then run `lake env lean Audit.lean` from the project directory. These lists identify the checks without distributing machine-specific build logs or requiring the original batch order.

Both audits included 18 additional declarations.

```text
Fresh.drive_eq Fresh.tape_exact Flip.perm Print.read_ok EndToEnd.randomize
EndToEnd.fix Det.run_three Det.run_single Det.step_ok Det.result_spec
Circuit.Dual.advance Random.run_single Colour.correct Random.run_three
Schedule.vegas Machine.Phys.from_empty Fresh.same_run Det.report_end
```

The 58-declaration audit also checked 33 other declarations.

```text
Fresh.transfer Det.three_deterministic Det.single_deterministic Det.Valid.law
Det.raw_correct Det.choose_scale Det.heavy_ok Det.split_ok Circuit.Dual.reports
Circuit.Public.deterministic Random.single_las_vegas Random.paid_expectation
Colour.separating Random.three_las_vegas Random.solve_three Random.solver
Schedule.body Schedule.header_ok Schedule.all_paths Schedule.average_square
Random.expected_budget Random.complete_one Random.round_bound Random.iteration
Random.tail_cap Board.pick_uniform Board.path_covers Board.result_correct
Circuit.Public.random Circuit.Index.pickMap Circuit.Index.count
Circuit.Form.compute Circuit.Eval.dots
```

The 27-declaration audit also checked `Schedule.deterministic` and `Circuit.Index.solve`.

</details>

| Export check | Observed outcome |
| --- | --- |
| `leanchecker` and `leanchecker-paranoid` | Both accepted the export. |
| `lean4lean` | Checked 13,345 declarations. |
| `con-leche` and `con-ron` | Each accepted 13,348 declarations in verified mode. |
| `nanoda_bin` | Checked 14,319 declarations with no errors and printed the three permitted axioms. |

The tools use different declaration counts. These checks share the exporter, choice of roots and interpretation of the model. They cannot establish that a different formulation has been proved. Compilation times are measurements of proof checking only.

## Manuscript checks

A clean three-pass pdfLaTeX build in a separate directory reproduced the PDF byte for byte. Both render sets matched page by page. The source-side AI inspected all 18 pages against the reference layout, including the three diagrams, tables, equation numbering, running heads, references and final statement map. All 13 reported font records were embedded. The PDF had 72 internal link rectangles with resolved destinations and 11 external link rectangles for nine references and two licenses. The opening action goes to the first page. Local inspection found no embedded files, forms, scripts or private paths. This check validates local targets and URL identities, without guaranteeing future availability of external sites.

This is an AI-generated research candidate. The checks supply no human proof review, endorsement, priority determination or guarantee of practical running time. For attribution and reuse see the [license map](LICENSE.md).
