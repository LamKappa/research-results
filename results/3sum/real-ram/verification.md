# Verification of Real 3SUM on the Additive Real RAM via Prescribed Matrix Entries

**AI research candidate · 3sum/real-ram/v4 · 1 January 2027**

The additive Real RAM and the short-word Word RAM are distinct. The paper uses the former. No human proof review is claimed.

[Paper, version 2 (20 pages)](paper.pdf) · [TeX](paper.tex) · [Previous edition](https://github.com/LamKappa/research-results/blob/c66f3616acb3aebff8930f192f22c5b9d4ff4cda/results/3sum/real-ram/README.md)

This revision changes the exposition only. The statements and arguments were compared with the preceding manuscript. The Lean sources, dependencies and computational evidence are unchanged. No new Lean build is claimed.

| Current file | SHA-256 |
| --- | --- |
| `paper.tex` | `94708fbde3af14666174fc834cd2a49baa18c20c2be5c5a783f144bcddb7d869` |
| `paper.pdf` | `7b9e0fb68c9055a8c0a257ebc22eca2f9c4a35f1bf868c45c44600d3372ee0c9` |

In manuscript version 2, [Theorem R (1.1)](paper.tex#L154), [Theorem D (1.2)](paper.tex#L161) and [Corollary S (1.3)](paper.tex#L167) are on page 3. [Lemma P (3.1)](paper.tex#L265) begins on page 4. The evidence note is on page 20. The [extended Lean entry](formal/RealT4/Paper.lean) for the additive Real RAM includes the time bounds. It does not give these bounds for the short-word Word RAM.

## Earlier verification record

The checks, dates, hashes and manuscript locations below refer to [the preceding edition](https://github.com/LamKappa/research-results/blob/c66f3616acb3aebff8930f192f22c5b9d4ff4cda/results/3sum/real-ram/verification.md) or the earlier versions identified there. The new text retains the same mathematical claims.

**AI research candidate · 16 December 2026. No human proof review is claimed.** Exact real copies, additions, subtractions and comparisons cost constant time. Every doubling is charged. Integer control and addressing use short words. Coefficients of stored reals can have polynomial bit length. **The proof gives no matching bound on an $O(\log n)$-bit Word RAM or under a charge based on coefficient length.**

[Theorems R and D and Corollary S](formal/RealT4/Paper.lean) · [Full time statements](formal/RealT4/PaperTime.lean#L94) · [Lemma P](formal/RealT4/PrescribedRam.lean#L19) · [Build and replay](formal/README.md) · [Checksums](formal/SHA256SUMS.txt)

## Versions and scope

**Documentation in v3.** The [research path](research/route.md) distinguishes our retrospective account from the published proofs. We checked the diagram against the sources and compared the files with the [fixed v2 snapshot](https://github.com/LamKappa/research-results/tree/f0e8eca6fedb8988753d719473562d1bb40fc1ea/results/3sum/real-ram). Only this page, the result page and the new route differ. The build, replay and export records below belong to v2. We did not rebuild the paper or rerun Lean for v3.

The [paper](https://github.com/LamKappa/research-results/blob/c66f3616acb3aebff8930f192f22c5b9d4ff4cda/results/3sum/real-ram/paper.pdf) and [TeX](https://github.com/LamKappa/research-results/blob/c66f3616acb3aebff8930f192f22c5b9d4ff4cda/results/3sum/real-ram/paper.tex) are version 1, dated 14 December 2026, [Hexagon 2612.02188v1](https://hexagonmath.org/2612.02188v1). The [original evidence](https://github.com/LamKappa/research-results/tree/c445d219781e87a60e66db52ad76e2c4ea5d7dfd/results/3sum/real-ram) corresponds to `3sum/real-ram/v1`. The note on page 18 accurately describes that version. The v2 revision added 16 Lean modules and expanded the entry file. All 170 original proof modules, the configuration and both paper files are byte-identical to v1. The v2 extension proves the RAM cost comparison, the probability and expectation calculation and the final asymptotic inequalities.

| Item | Size | SHA-256 |
| --- | --- | --- |
| `paper.tex` | 65,025 bytes | `190d2383d5faf9bcdd1245add73d1342818029320904f1e7099063ad83beb40c` |
| `paper.pdf` | 275,314 bytes, 18 pages | `dbf8d489f641c3a5dabdf15c20498f8e642e2bcd64096158a062db73066ba74a` |
| Lean and Lake inputs | 190 files, 770,788 bytes | `ad32fb11e03517cf82274f3ef80c31b46ad211b22e9557183451343ff76dea32` |
| `formal/SHA256SUMS.txt` | 190 lines | `59c967d7cfb65ddfb44d95644eee663af303c660f3b149541045a8579aa92fc4` |
| `formal/lake-manifest.json` | 9 pinned Git dependencies | `7ed0bee10486626cc3521c421abccffcb1b99c48d371a1087db6d41e0194bded` |
| `formal/RealT4.lean` | 31 declaration checks | `ab29375e261031c91080faab33449699148330a422add65c56d0f46bb42aaf59` |

## Statement map

Every declaration below has namespace `RealT4`. One program for each variant and its constants are fixed before the size, data and random source. The short-word, execution and correctness statements cover all natural sizes, including 0 and 1. The asymptotic time inequalities apply for $n\ge 2$.

| Manuscript | Entry added in v2 | Original finite result and conclusion |
| --- | --- | --- |
| R, pp. 1, 7–9, 15–17 | [`Ram.theoremR`](formal/RealT4/Paper.lean#L9) | [`real_three_sum_las_vegas`](formal/RealT4/Main.lean#L77) gives the squared finite sum. The v2 entry proves correct termination on every stream and expected RAM time at most $n^{3/2}\exp(C\sqrt{\log n})$ for each fixed input. |
| D, pp. 1, 7–8, 10–17 | [`Ram.theoremD`](formal/RealT4/Paper.lean#L13) | [`real_three_sum_deterministic`](formal/RealT4/Main.lean#L88) gives the cubed finite time. The v2 entry proves the same output specification and worst-case RAM time at most $n^{5/3}\exp(C\sqrt{\log n})$. |
| S, pp. 1, 15–17 | [`Ram.corollaryS`](formal/RealT4/Paper.lean#L18) | [`real_three_sum_single_las_vegas`](formal/RealT4/Main.lean#L82) and [`real_three_sum_single_deterministic`](formal/RealT4/Main.lean#L93) give separate finite bounds. The two conclusions retain their respective randomness, time and termination guarantees for the one-list problem. |
| P, pp. 3–5, 16 | [`Ram.lemmaP`](formal/RealT4/PrescribedRam.lean#L39) | [`AP.physical`](formal/RealT4/PhysicalAP.lean#L13) gives a materialized product and a finite footprint. The v2 entry proves the order, time, space and word length of this invocation. |

For R and D, each of $A,B,C$ has length at most $n$. For each $k$ in the original $C$, [`Correct`](formal/RealT4/Input.lean) requires an answer at position $k$. It must be either a true flag with actual zero-based indices satisfying $A[i]+B[j]=C[k]$ or `(false,0,0)` with no such pair. For S, [`DistinctCorrect`](formal/RealT4/Single.lean) requires three pairwise distinct original positions with $X[i]+X[j]+X[k]=0$, or the same negative record. Empty lists, repeats, zero and negative reals are allowed. The two [pointwise equivalences](formal/RealT4/Claims.lean#L45) read `target_iff` and `distinct_iff`. A decision follows by asking whether any flag is true.

For P, [`RawOK`](formal/RealT4/APSize.lean) bounds each length, name, weight magnitude and $K$ by $2^u$, with $K\ge1$ and bucket numbers below $K$. The program accepts any positive real scale. It returns a pointer to the $q$ ordered rows of $K$ signed integers in [`AP.product`](formal/RealT4/Prescribed.lean). Equal requests keep their multiplicity. Matching record weights add before the mathematical product. This endpoint returns the list in RAM. The 3SUM endpoints also serialize the final answers. With $m=|X|+|Y|$, the [input and core charge](formal/RealT4/ProductPrice.lean#L10) is at most $300032(1+m+KqS(q)^5)(u+1)^2$ ticks. The proof absorbs the RAM simulation, both input representations, allocated rows, stack fields and fixed registers into a single constant times this expression, even for $q=0$ and $u=0$. The bit bound is a fixed multiple of $u+1$.

## How a RAM step enters the proof

[`Ram.compile_eq`](formal/RealT4/Instructions.lean#L164) erases the typed program to a finite control tree and proves equality with the v1 pointer interpreter. Each heap address selects four fields in parallel banks, a finite tag, two short magnitudes and one real. A sign can be encoded in the tag. [`Ram.two_reads`](formal/RealT4/BankStep.lean#L57) factors each local operation through two addressed rows. The result is a retained pointer or one new row. Real operations are copying, addition, subtraction and strict comparison. A signed short weight acts by charged additions and doublings. No instruction converts the contents of a real register to an address.

[`Steps`](formal/RealT4/Execution.lean) defines the restricted RAM by finite executions. Local instruction schedules count four transfers per row, two more operations per allocation, the six fields of a stack frame on entry and exit, and fixed slots for moves, arithmetic, tests and jumps. Unused slots can copy a register. A conditional executes just its selected arm. A nonempty scan links two pairs before its body and two afterwards. A counted iteration appends the index and two pairs. In [`Ram.compiled`](formal/RealT4/Simulation.lean#L275) induction constructs these executions, comparing their step counts to actual pointer ticks. Append-only growth transports the final magnitude bound to earlier stores. The nondecreasing-tail escape in the v1 interpreter is impossible on legal cells.

The [loader](formal/RealT4/Loader.lean) exposes ordinary scalar, pair and list data. The [ports](formal/RealT4/Ports.lean) charge the bit cursor, calls and final writes of a flag and two indices per answer. The stack bounds and [allocation inequalities](formal/RealT4/Workspace.lean) hold on individual runs. [`Ram.Addressable`](formal/RealT4/Hardware.lean#L25) reserves room for static labels and literals, time-scaled temporary offsets and the heap bound. [`Ram.short`](formal/RealT4/PaperTime.lean#L15) proves the resulting bit length is at most $W\log(n+2)$ for an input-independent $W$.

The [RAM clocks](formal/RealT4/PaperTime.lean#L24) combine those phases. R computes the header from $n$ before loading the raw input and generating the tape. D has the header inside its deterministic program. In both cases the returned record stream is the one charged. [`Steps.unique`](formal/RealT4/Clock.lean#L14) proves that any two successful derivations give the same heap, pointer, time and frame peak, even with different valid bounds. Classical choice in `clock` projects that unique step count for analysis. Execution uses no choice, proof trajectory, time allowance or supplied answer.

## Probability and asymptotic conversion

Write $H=6(1+\lfloor\ell(n)/6\rfloor)+1$, $D_0=64H^2$, $\ell(n)=\lfloor\log_2 n\rfloor$ for positive $n$, $\ell(0)=0$ and $S(n)=2^{1+\lfloor\sqrt{\ell(n)}\rfloor}$. For each fixed input the generator reads exactly $D_0$ successive bits. In addition to the cell charges the v1 generator pays $(4H+4)64H+1$ ticks. [`Flip.perm`](formal/RealT4/Flip.lean) matches the prefixes to all tapes. Both the full outcome and the v2 clock depend only on these bits.

[`Fair.Law`](formal/RealT4/Fair.lean) assigns probabilities to finite histories of a stream. Independence and fairness specify that extending any history by either bit multiplies its mass by $1/2$. The file gives a law satisfying this condition, proves independence from past events and derives mass $2^{-D_0}$ for each prefix. Its expectation for a prefix-dependent cost is unchanged by extending the observation length or changing representative streams. This suffices for the bounded number of reads here.

Let $T(z)$ denote the v1 tick count, $T_{\rm det}$ its deterministic counterpart and $\tau$ the actual RAM clock of the corresponding program. For some fixed $b$ for each program, the v1 bounds are

$$
\left(\sum_{z\in\lbrace 0,1\rbrace^{D_0}} T(z)\right)^2
\le 2^{2D_0}(n+1)^3 S(n)^b,\qquad
T_{\rm det}^3\le(n+1)^5 S(n)^b .
$$

The comparison is $\tau\le512T$ on each path and $\tau_{\rm det}\le512T_{\rm det}$ for the deterministic runs. [`Fair.expected_le`](formal/RealT4/Fair.lean#L165) divides by the prefix count before squaring the mean. This gives $\mathbb E[\tau]\le512t$ for $t\ge0$ with $t^2\le(n+1)^3S(n)^b$. It uses no second-moment assumption. [`Rates.square` and `Rates.cube`](formal/RealT4/RamRates.lean#L88) absorb the fixed multiplier, the shift by one and all slack into the exponential factor. For $n\ge2$ the proof bounds $\log S(n)$ by $2\sqrt{\log n}$. The leading power $n^{a/d}$ is written $\exp((a/d)\log n)$ in Lean. These logarithms and exponentials are used only in the analysis.

## Proof paths and limits

- P uses the squared-norm digit to isolate requested rows. The descending pass shares shifts. Signed coefficients, including unused positions, must fit the bias before comparison can recover any digit. See [Prescribed](formal/RealT4/Prescribed.lean) and [APCost](formal/RealT4/APCost.lean).
- R uses [contraction with rejection](formal/RealT4/Trial.lean) and a [mean cleanup bound](formal/RealT4/Pricing.lean). An early return may be charged a larger allowance than it consumes. Empty factors and a vanishing scale have direct exits.
- D uses [a guarded scale test](formal/RealT4/Threshold.lean), [a heavy point](formal/RealT4/HeavyPoint.lean), [full-cell gap checks](formal/RealT4/Bridge.lean) and [progress](formal/RealT4/Iterate.lean). A virtual cut never supplies a witness.
- S uses [two separating bit positions](formal/RealT4/Colour.lean) and all $24H^2$ assignments. [PaintPrice](formal/RealT4/PaintPrice.lean) interchanges finite sums for one shared tape. Independence between splits is unnecessary.

The proof covers the four named claims by the indicated programs. The [batch implementation](formal/RealT4/JoinCompiler.lean) and [two-point tests](formal/RealT4/PairCompiler.lean) verify the specific uses needed here. The informal general batching scheme, every expository argument, comparisons with earlier work and priority are outside the formal claim. The cost model is an abstract additive Real RAM with padded local instructions. The proof does not certify a CPU compiler, a physical entropy source or a numerical implementation.

## Checks on the fixed evidence

For v2, on 16 December 2026 the source-side AI and a nonauthor AI reviewer separately built the project on the same arm64 Mac running macOS 15.7.4. Each used a blank project output directory, a fresh home for each stage, no inherited Lean paths, one Lean worker, network access disabled for the build and replay, and its own copy of the pinned external package checkouts and their cached objects. The SDK was Lean 4.35.0 at `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` with Lake 5.0.0-src+eb6cafb. Mathlib was at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Both runs checked all nine origins, commits and tracked source status. They compiled the 170 original modules under `RealT4.Main`, checked that the sources and locks remained identical and added the 16 modules added in v2 and the enlarged root. No prebuilt project objects were supplied. Neither run rebuilt the SDK or all external libraries.

| Local check | Clean build, both stages | Entry | Kernel replay | Largest reported RSS |
| --- | ---: | ---: | ---: | ---: |
| Source-side AI | 1015.28 s | 12.16 s | 573.52 s | 2.92 GiB |
| Nonauthor AI | 1085.24 s | 13.61 s | 678.64 s | 2.59 GiB |

The times are elapsed seconds on a shared machine and exclude copying the external packages. RSS is the largest process figure reported by the local timing tool across these commands. It does not measure aggregate machine use.

All 187 generated project `.olean` files matched byte for byte across the two builds.

Both runs built and replayed all 187 project modules. The 31 entry types and transitive axiom reports were identical, with combined output SHA-256 `fce436f8d6a25b27e60b86ec92396df429fed2b44afa8bf1dfa34f50365e87d7`. Each declaration uses only `propext`, `Classical.choice` and `Quot.sound`. The review checked the seven v1 declarations, four v2 paper entries and twenty supporting checks. A supplementary independent audit covered 102 declarations, including the original seven and the public theorems in the added modules. All axiom sets were subsets of the same three. No proof holes, new axioms or native decision proofs were found in the project sources.

The nonauthor reviewer independently reconstructed the named claims from the paper, compared the actual predicates and definitions, checked the timing and randomness assumptions and repeated the build and kernel replay. The reviewers share a model family, host, SDK and upstream cache provenance. No cross-machine independence or human review is claimed. The two local kernel runs replay project definitions against the imported dependencies.

A supplementary export from the checked development build contained all 31 named theorem declarations. Its 125,938,846 bytes had SHA-256 `324ea0c0469297c6f1b55c9728ac63f6ebea11570dfb3732258af759870b09ce`. The SDK's `leanchecker-paranoid` accepted it. Nanoda reported 22,438 checked declarations, zero errors and the same three permitted axioms. These checks shared a single export path. See the [commands](formal/README.md#optional-export-checks).

The paper was rebuilt in a separate directory with the [three-pass pdfLaTeX commands](README.md#rebuilding-and-citing). The PDF reproduced byte for byte. The source-side AI inspected all 18 rendered pages, including the header, figures, formulas, evidence table and references. The layout check against the credited template passed.

## Rebuilding the checksums

Run Python 3 from the directory containing this file. The project digest uses paths starting with `formal/`. The checksum list uses paths relative to the build directory. Neither includes documentation or generated build files.

```python
from pathlib import Path
import hashlib, json
def sha(b):
    return hashlib.sha256(b).hexdigest()
root = Path("formal")
files = sorted(p for p in root.rglob("*") if p.is_file() and ".lake" not in p.parts
               and (p.suffix == ".lean" or p.name in
                    {"lean-toolchain", "lakefile.toml", "lake-manifest.json"}))
assert len(files) == 190
items = {p.as_posix(): sha(p.read_bytes()) for p in files}
payload = json.dumps(items, sort_keys=True, indent=2, ensure_ascii=False) + "\n"
lines = "".join(items[name] + "  " + name[7:] + "\n" for name in sorted(items))
assert lines.encode() == (root / "SHA256SUMS.txt").read_bytes()
print(sha(payload.encode()), sha(lines.encode()))
```

The original paper and documentation, including the v3 research path, are available under CC BY 4.0. The original Lean files, proofs added in v2 and configuration are available under Apache-2.0 within the [license scope](LICENSE.md). LamKappa serves as release maintainer. Please use the [reporting instructions](README.md#reporting-a-problem) for possible errors.
