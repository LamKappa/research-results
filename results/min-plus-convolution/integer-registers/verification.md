# Verification of Integer Min-Plus Convolution with Unbounded Integer Registers

**AI research candidate · min-plus-convolution/integer-registers/v2 · 16 December 2026.** Theorem A concerns unbounded integer registers with unit-cost addition, subtraction and comparison. The remaining work is bit charged. No corresponding short-word Word RAM bound or arbitrary-real-input bound is claimed. No human proof review is claimed. There has been no peer review.

GitHub v2 fixes formula rendering in the README. The paper, all Lean files and the verification results below remain those of v1. No new proof review or Lean run was performed for v2.

[Manuscript](paper.pdf) · [TeX](paper.tex) · [Binary endpoint](formal/MinPlus/Machine.lean) · [Finite charge](formal/MinPlus/Endpoint.lean) · [Reproduction](formal/README.md)

## Reviewed bytes

| Object | SHA-256 |
| --- | --- |
| paper.tex | `5bff4357ac6c956c8ef5b23740c464d6a89844b9a3c88ecf1578b25de84a0267` |
| paper.pdf, 11 pages | `f3aa23b110a53ebd0e1cea3d644c74863b9eeaaeda43ccb8d86ca6432be5d4b2` |
| [73 input checksums](formal/SHA256SUMS.txt) | `359248ffe56d6be53e868be0a4c93ebf4bbf5b6c2bf8903d68099eb9bf67141a` |
| Project map, using paths under formal/ | `9a270267b051fecb042068a60cd30c3eea0d3b39d14055fb758a4f0a3096c0ea` |

The map uses the same 70 Lean files and three package inputs as the checksums. Hash a JSON object mapping each prefixed path to its lowercase file digest, keys sorted, two-space indentation, UTF-8 and final LF. The map excludes explanatory pages, experiments and external dependency contents. The lock records dependency revisions.

## Statement map

Names in the table are relative to `MinPlus` except for `IntegerAP` and `RealT4`. The two programs use the same diagonal reduction. Only A uses the formally checked product implementation.

| Paper | Definition and evidence | Scope |
| --- | --- | --- |
| A, pp. 1–3, 6–7 | [Wire.verified](formal/MinPlus/Machine.lean), [Wire.unput](formal/MinPlus/Binary.lean), [Signed.Spec and Solved](formal/Signed.lean) | For **every** pair of sign and binary magnitude arrays, decoded output and charge belong to the same run. No witness, packed digits, answer table or price guarantee is an input. A true sign bit means negative. Empty magnitudes, leading zeros, signed zeros and empty arrays are allowed. |
| Lemma 1 | [Diag.start, descend, finish](formal/Diagonal.lean), [Frame.loop_ok](formal/MinPlus/Loop.lean) | Coarse ties, four counts, choice and all levels of witness search. Lean's round index is one below the old truncation scale. |
| Lemma 2 | [Frame.raw](formal/MinPlus/Records.lean), [Frame.legal, cost_batch and final_read](formal/MinPlus/Batch.lean) | Offset matching, exact sparse count, legal field bounds, array lengths and charges, full-precision recount. |
| Lemma 3 | [AP.physical](formal/RealT4/PhysicalAP.lean), [IntegerAP.start_up, certified and read_ok](formal/IntegerAP.lean), [IntegerAP.priced](formal/IntegerPrice.lean) | Integer heap from seed one, exact embedding into the fixed additive program, output pointer and readback, actual tick counter and word-width surcharge. The last price bound specializes to the sizes used here. |
| A, final merge | [Diag.tally_flat](formal/Merge.lean), [Signed.outputs_ok](formal/Bridge.lean), [end_to_end](formal/MinPlus/Main.lean) | Disjoint equal-sized left blocks, valid original pair, signed minimum, complete tie count. Padding and irrelevant diagonals are discarded. |
| A, Section 7 | [Wire.machine_eq](formal/MinPlus/Machine.lean) and [Wire.binary, allowance and volume_sq](formal/MinPlus/Endpoint.lean) | A cached implementation has the same output and charge. The finite bound in the paper and the squared size inequality hold without instance promises. |
| B, Appendix A | [Paper proof](paper.pdf#page=8) | Replaces the product by lifted linear circuits. No Lean proof of this strengthened product or time bound. |

**Cost interpretation.** The underlying product executes a fixed pointer instruction tree from empty memory. The integer interpreter simulates that tree with matching branches, heap allocations and cost. Wide values use no bit inspection or arithmetic beyond the specified primitives. Short arithmetic, including division, pays a squared width per tick. The controller charges the actual sequence of batches, sized table passes, loop control, merge and binary conversion. Its account uses budgets for the scans, including reads and writes. Section 7.2 shows why these charges suffice up to constants on Model A, using indexed arrays, normalized input storage, ordinary bit algorithms and constant-arity pointer operations. That implementation argument and the conversion to big O are paper proofs. Lean does not provide a gate-level bit simulation of the controller, a verified native compiler or a timing measurement of generated code.

## What was checked

All final reviews and runs were on 16 December 2026. OpenAI models working through Codex performed them and can share blind spots.

- The source team reviewed the signed shift, indexing, refinement, count recovery, two product proofs and costs. The publication PDF was rebuilt from a fresh directory with TeX Live 2026 and matched byte for byte. The source reviewer checked all 11 rendered pages against the series layout, links, embedded fonts and metadata.
- A separate AI reader who did not derive the proofs, write the paper or implement the algorithms reconstructed both paper proofs, including degree and depth bounds, the distinct row and column uses of the lift, comparison decoding and Chinese remaindering. The final text specifies occupied slots explicitly. This reader examined all 11 final pages.
- A different nonauthor AI reviewer checked the claim map against the final text and proof sources, rebuilt and replayed the project, and checked a separate local Lean statement using the cardinality of a filtered Cartesian product of indices. That supplementary audit is outside the distributed source set. The distributed definition counts eligible left indices, each paired with its unique right index.
- Both fresh project builds used the same arm64 Mac, Lean 4.35.0, Lake 5.0.0-src+eb6cafb and local copies of the same precompiled external dependency caches, with separate project directories, fresh home directories and no inherited Lean search path. The nine locked dependencies include Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Neither run rebuilt the SDK or external libraries from source. Network retrieval and cross-host portability were not tested.

| Run | Build | Kernel replay | Result |
| --- | ---: | ---: | --- |
| Source team | 209 s | 256 s | 70 project modules, 10 entry axiom reports |
| Nonauthor AI | 255 s | 242 s | 70 project modules, 10 entry and 10 additional axiom reports |

Both runs passed the before and after checksum checks. Each module was replayed once per run with imports already loaded. The reported transitive axioms were only `propext`, `Classical.choice` and `Quot.sound`. The source review found no proof holes, added axioms or native decision proofs. The independent review confirmed that the 56 reused project modules form the import closure of the upstream physical product. No other upstream project modules are bundled.

The source team also exported all ten named theorem roots in [the entry file](formal/MinPlus.lean), checked that the names were present and replayed their shared dependency export. The lean4export 3.1.0 stream had 60,597,369 bytes and SHA-256 `407873d4511b6312ac88d18b51c5967a9bf4a51e9263004c6c0a69bfcfc55329`. The [supplementary commands](formal/README.md#optional-export-check) passed with leanchecker, leanchecker-paranoid, Nanoda, lean4lean, con-leche and con-ron. They share the export mechanism. The independent rebuild used ordinary module replay.

## Finite checks and scope

The source review also used local finite tests of the reduction against enumeration, recursive transforms against direct field evaluation, and packed recovery across two primes. These checks are supplementary and are not inputs to either proof. They covered small instances and one level of fixed-kernel recursion. They did not establish asymptotic bounds, run the general prime-selection algorithm or execute a full convolution using the lifted circuit.
