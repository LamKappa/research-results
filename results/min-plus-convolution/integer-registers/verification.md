# Verification of Integer Min-Plus Convolution with Unbounded Integer Registers

**AI research candidate · min-plus-convolution/integer-registers/v6 · 1 January 2027**

The algorithms use unbounded integer registers. The time bound does not apply to the short-word Word RAM. No human proof review is claimed.

[Paper, version 2 (13 pages)](paper.pdf) · [TeX](paper.tex) · [Previous edition](https://github.com/LamKappa/research-results/blob/a74874c570bafd7225bb48c008e8c64653eee929/results/min-plus-convolution/integer-registers/README.md)

This revision changes the exposition only. The statements and arguments were compared with the preceding manuscript. The Lean sources, dependencies and computational evidence are unchanged. No new Lean build is claimed.

| Current file | SHA-256 |
| --- | --- |
| `paper.tex` | `352e228f54f8e4437e4112ba4abc045c1da118c2dc231af424133b053c345cdc` |
| `paper.pdf` | `8624664eab7ebb45d771b03c6722785a63e7d06de48643bbdd5a5bbff08fc45b` |

[Theorem A, 1.1](paper.tex#L134) and [Theorem B, 1.2](paper.tex#L141) retain the original two bounds. The proofs appear on pages 3–9 and 10–12, respectively. The original Lemmas 1–3 are now 3.1, 4.1 and 5.1. Equation (1) in the original paper is now (4.1).

## Earlier verification record

The checks, dates, hashes and manuscript locations below refer to [the preceding edition](https://github.com/LamKappa/research-results/blob/a74874c570bafd7225bb48c008e8c64653eee929/results/min-plus-convolution/integer-registers/verification.md) or the earlier versions identified there. The new text retains the same mathematical claims.

**AI research candidate · min-plus-convolution/integer-registers/v5 · 16 December 2026.** The two programs use unbounded integer registers with unit-cost addition, subtraction and comparison. Ordinary work is bit charged. No corresponding short-word Word RAM or arbitrary-real-input result is claimed. No human proof review is claimed. There has been no peer review.

[Theorem A](formal/Evidence/TheoremA.lean#L81) · [Theorem B](formal/Evidence/TheoremB.lean#L16) · [Rebuild instructions](formal/README.md) · [Manuscript](https://github.com/LamKappa/research-results/blob/a74874c570bafd7225bb48c008e8c64653eee929/results/min-plus-convolution/integer-registers/paper.pdf) · [Source](https://github.com/LamKappa/research-results/blob/a74874c570bafd7225bb48c008e8c64653eee929/results/min-plus-convolution/integer-registers/paper.tex)

Version 5 adds the [AI research path](research/route.md). Its sources are the v1 paper, the [prescribed-entry result](https://github.com/LamKappa/research-results/blob/c445d219781e87a60e66db52ad76e2c4ea5d7dfd/results/3sum/real-ram/paper.tex#L250) and the v3 proof and review records. The checks below are unchanged. We did not recompile the paper or rerun Lean for v5.

## Which version does the evidence cover?

This is a proof supplement to the [v1 paper](https://github.com/LamKappa/research-results/releases/tag/min-plus-convolution/integer-registers/v1). Its TeX and PDF remain unchanged. Their remarks about formal coverage describe v1. The [v2 display revision](https://github.com/LamKappa/research-results/tree/eb25005dbfdb42765240ddcd19905b5105408ad4/results/min-plus-convolution/integer-registers) is the baseline for this supplement. It retains the original 70 Lean sources. Version 3 adds 58 Lean files, including a new entry file, and changes the build targets and input checksums. Toolchain and dependency lock are unchanged.

| Object | SHA-256 |
| --- | --- |
| paper.tex | `5bff4357ac6c956c8ef5b23740c464d6a89844b9a3c88ecf1578b25de84a0267` |
| paper.pdf, 11 pages | `f3aa23b110a53ebd0e1cea3d644c74863b9eeaaeda43ccb8d86ca6432be5d4b2` |
| [131 build input checksums](formal/SHA256SUMS.txt) | `b45ff255cb0a571c2a5a25e3e9b64341a5c4551d95d084d54de2df7610b9f6e8` |
| Lean project map, paths beginning with formal/ | `af356fbc96bfd9ead719997e0ecb2bb43868ab02af0f1ab15834c2ea3695500b` |

The map is a JSON object with one lowercase file digest per path, keys sorted, two-space indentation, UTF-8 and final LF. It covers the same sources and three build inputs as the checksum list. It excludes documentation and external library contents.

## Main statements

The declarations accept just two arbitrary finite arrays of signed binary words. For each one, the same [controller run](formal/Evidence/Control.lean#L14) supplies its binary output and charged time. Both implementations agree on the entire output with the earlier functional specification. B uses the old product as a correctness specification in the proof. Executing B never invokes that product. Neither final statement assumes a subroutine's availability, accuracy or cost.

| Claim | Fixed program and formal result |
| --- | --- |
| [A, line 119](https://github.com/LamKappa/research-results/blob/a74874c570bafd7225bb48c008e8c64653eee929/results/min-plus-convolution/integer-registers/paper.tex#L119), pp. 1–7 | [MinPlus.TheoremA](formal/Evidence/TheoremA.lean#L81) uses an integer pointer program. Its charge $T$ satisfies $T^2\le (L+1)^3 F_A^2$ with $F_A=8\cdot 10^{21}\cdot 2^{30 e(L)}(B+10)^6$. |
| [B, line 126](https://github.com/LamKappa/research-results/blob/a74874c570bafd7225bb48c008e8c64653eee929/results/min-plus-convolution/integer-registers/paper.tex#L126), pp. 1 and 8–10 | [MinPlus.TheoremB](formal/Evidence/TheoremB.lean#L16) uses a single-prime transform per band. Its charge satisfies $T^2\le (L+1)^3 F_B^2$ with $F_B=8(10^{20}+3^{53})(B+20)^{58}$. |

Here $L$ is total length, $B$ is the [supplied precision and address parameter](formal/MinPlus/Binary.lean) and $e(L)$ is the integer square root of the integer binary logarithm of $L+2$. The [rate proof](formal/Evidence/Rate.lean) derives the natural-number forms using the squared volume bound. All quantities are nonnegative. Taking square roots gives the claimed three-halves bounds, with the exponential factor depending only on length. Both algorithms are deterministic and use no random source. These conservative constants and exponents are fixed before the input.

The [specification](formal/Signed.lean) requires a minimum, one attaining pair in original coordinates and the exact multiplicity at every valid sum. For each sum $k$ the map $i\mapsto(i,k-i)$ is a bijection from the filtered original left indices onto all ordered attaining pairs. Empty arrays give zero output rows. The [output conversion](formal/Evidence/ControlOutput.lean) writes all four fields in binary.

## Reduction and machine correspondence

| Paper | Checked definitions and implications |
| --- | --- |
| Sections 2–3 and Lemma 1 | [Addressed prescan](formal/Evidence/ControlScan.lean#L71) and [input charges](formal/Evidence/ControlInput.lean#L285) cover redundant zeros and both input passes. [Signed](formal/Signed.lean) separates valid pairs from padding. [MinPlus.survivors](formal/Evidence/Local.lean#L11) handles any maximizing bit choice among old maximizers. |
| Lemma 2 | [MinPlus.tables](formal/Evidence/Local.lean#L28) generates exactly $n,4n,n$ records with a size-dependent charge. [Frame.raw](formal/MinPlus/Records.lean#L139) proves both directions of the displacement and score tests. [Control.batch_run](formal/Evidence/ControlBatch.lean#L41) includes readback. |
| Lemma 3 | [MinPlus.Charged.prescribed](formal/Evidence/Prescribed.lean#L20) handles general legal single-bucket input lists and repeated requests. [IntegerAP](formal/IntegerAP.lean) starts with one, simulates the prescribed-entry pointer program and charges traversal of its output. [PrimeWord.ap_exact](formal/Evidence/PrimeWord.lean#L447) supplies the bounded arithmetic implementation. |
| Sections 4, 6 and 7 | [ControlLoop](formal/Evidence/ControlLoop.lean) executes all four bit-pair batches and each level of descent. The [last batch](formal/Evidence/Control.lean) recounts at full precision. [ControlMerge](formal/Evidence/ControlMerge.lean) adds only winning blocks. [ControlBound](formal/Evidence/ControlBound.lean) and [TheoremA](formal/Evidence/TheoremA.lean) collect the costs and derive the rates. |

Model A is formalized as a charged abstract program with ordinary tapes, bounded records, indexed arrays, tries, loops and wide-register operations. The controller computes its precision and lengths before sizing its normalized work areas. [Scalar operations](formal/Evidence/ControlWord.lean) have explicit bit-tape implementations, including guarded shifts on ordinary values. A record expression pays for its scalar widths, addressed loads, the control path and write. Loop traversals charge their visits, terminal tests and materialization. Bounded arithmetic in the pointer program pays a squared width per tick. Its bit-tape simulation has uniform constant factors. For example, the full output of an ordinary arithmetic gate fits a charge of 512 times the squared port width. The estimates count Model A work up to constant factors.

## Why the second implementation suffices

1. **The modulus can depend on the band.** A single request row determines the left block. There are only $N$ possible output indices, so an occupied band of width $D$ has $D\le N$. With $n=Nb$ requests the row capacity $r=\lfloor n/D\rfloor$ is at least $b$. The [one-prime proof](formal/Evidence/OnePrime.lean#L86) shows that the actual answers lie in $[0,b]$. [PrimeSetup](formal/Evidence/PrimeSetup.lean) computes an odd prime above $r$ and a generator. A bounded sieve and search implement these choices. Prime existence and cyclicity justify success.
2. **The field circuit is constructed.** [FastCost](formal/Evidence/FastCost.lean) uses a cyclic vector of twice the transform length and subtraction of opposite halves for the signed wrap. [FastLevel](formal/Evidence/FastLevel.lean) verifies the level on impulses and extends by linearity. [FastChirp](formal/Evidence/FastChirp.lean) proves the full transform, reduction of its integer lift, size and coefficient bounds. [FastGeneration](formal/Evidence/FastGeneration.lean) counts generation and fixed-side work. [FastAddress](formal/Evidence/FastAddress.lean) bounds the banks. The concrete selectors use short indices, signed permutations, powers and short arithmetic, with [bit-tape inversion](formal/Evidence/PrimeInverse.lean). No arbitrary user-supplied selector is part of either theorem.
3. **Only paid auxiliary additions, subtractions and comparisons are used.** [FastRun](formal/Evidence/FastRun.lean) implements known scalar actions by doubling and addition. [Meter](formal/Evidence/Meter.lean) counts the ladder, descending shifts and signed digit decoder. [Pass](formal/Evidence/Pass.lean) uses direct short-key tries, a padded second cycle and bias followed by threshold comparisons. The proof of [recovery](formal/Evidence/Recover.lean) separates integer rows from columns and uses symmetry only after reduction. [Readout](formal/Evidence/Readout.lean) folds the decoded ordinary digits and evaluates the occupied slots.
4. **Costs belong to the execution.** [Measured](formal/Evidence/Measured.lean) bounds the two vector runs uniformly in their data using their input-independent clocks. [ChargeProof](formal/Evidence/ChargeProof.lean#L59) covers all $2D+1$ complete vector calls. [Dispatch](formal/Evidence/Dispatch.lean) computes every band and gathers answers in request order. [AllPages](formal/Evidence/AllPages.lean) bounds this product interface by $n(u+10)^{53}$, including empty bands. [The fixed implementation](formal/Evidence/TheoremB.lean#L11) supplies the controller contract.

**Limits.** Theorem B states a convolution guarantee. This implementation establishes it without formalizing the appendix's generic multiple-prime product, Chinese remaindering, name sort or half-step binary search verbatim. Both results use the v3 controller charges. The original finite account in Section 7 is still available in the v1 sources.

The circuit semantics materialize each layer before successor lookups. They do not assert a bound on the Lean evaluator or its code generator. An auxiliary direct-leaf evaluation completed, while three recursive native evaluation attempts hit local CPU limits. Generated code may reconstruct a bank per coordinate. We did not establish the cause of those timeouts or obtain an end-to-end native runtime measurement. None of the mathematical proofs relies on these experiments.

## Reproduction and trust

The source-side and nonauthor checks used separate clean copies of the same build inputs, separate home directories, no inherited Lean search paths and local copies of precompiled external dependencies. Both used the same arm64 Mac and Lean 4.35.0 SDK, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. All nine dependency revisions are fixed in the [manifest](formal/lake-manifest.json), including Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. These checks do not rebuild the SDK or all external libraries from source. No remote retrieval or cross-host test is claimed.

A separate AI reader compared the two theorems and the three numbered lemmas with the mathematical text and the implementation differences. A nonauthor AI reviewer also raised two issues before the final build. Long strings of redundant zeros now pay for their actual input addresses. Materialized banks, plan generation and all vector calls now have explicit checks. The models worked through Codex and may share blind spots.

Both new builds completed without project warnings. The source build and replay took 769 s and 579 s. The independent build and replay took 764 s and 577 s. Each run checked the same 131 inputs before and after and replayed all 128 project modules once, with external imports loaded. Both checked ten original and forty additional transitive axiom sets. All sets were contained in `propext`, `Classical.choice` and `Quot.sound`. Each of the two main theorems used exactly these three. Source inspection found no proof holes, extra axioms or native decision proofs.

The nonauthor reviewer also checked three separate local goals. They recast the two endpoint specifications using the cardinality of the set of ordered pairs, checked the expanded time factors, and proved equality of the two complete binary answer arrays. These audit goals use the main theorems. They are outside the distributed source set. The checks support the stated abstract model and the implementations described here. They do not certify the historical literature comparisons.

### Additional export checks

The source team exported the 50 roots and their dependencies from the same checked inputs. The lean4export 3.1.0 stream had 254,973,065 bytes and SHA-256 `23b41c4134023ffd837ad097d39bcf3a88a044892e64ae44201f3ceb4c8a5b1e`. All 50 names were present. The only axioms in the stream were `propext`, `Quot.sound` and `Classical.choice`. The five commands below accepted it. These checks share the export path. The last two reported reordering two natural-number declarations before accepting the stream.

```sh
# From the built formal directory, using the tested SDK binaries
set -eu
mkdir export-check
awk '/^#print axioms / {print $3}' MinPlus.lean Evidence.lean > export-check/roots.txt
lake env leanexport Evidence -- $(cat export-check/roots.txt) > export-check/proof.ndjson
leanchecker --from-export export-check/proof.ndjson
leanchecker-paranoid --from-export export-check/proof.ndjson
lean4lean --import export-check/proof.ndjson
con-leche --verified --jobs=1 export-check/proof.ndjson
con-ron --verified --jobs=1 export-check/proof.ndjson
```

**Nanoda results depend on the checker version.** The SDK's Nanoda 0.4.19 exhausted its stack on the combined export and on each main theorem exported separately. That binary ignored the JSON stack setting in configuration probes. We retain these unsuccessful results. They are distinct from the Lean kernel replays and the native evaluation trials.

A separate check with [Nanoda 0.4.33, fixed source commit](https://github.com/ammkrn/nanoda_lib/tree/7aa17cf6d5aca6a298db935f5a317076db2d1e25) **accepted the same 50-root export**. One worker with a 256 MiB checking stack reported 38,077 declarations checked with no errors, exit code zero and only the three standard axioms above. This check took 22.90 seconds on the same host. The checker was built separately with Rust and Cargo 1.89.0 using `cargo build --locked --release` and the upstream Cargo.lock (SHA-256 `b5e760944612c80f23247460dbbdfc76974274644e15aed2689652877f4ee8f2`). Its source, binary and dependencies do not enter the Lean project. No installed SDK component was replaced. For this external check the process had no network access and the export was unchanged before and after checking.

To reproduce it, use that checkout and binary, a fresh working directory with the export at the path below, and this configuration. The [worker implementation](https://github.com/ammkrn/nanoda_lib/blob/7aa17cf6d5aca6a298db935f5a317076db2d1e25/src/tc.rs#L149-L177) applies the setting to the checking thread.

```json
{
  "use_stdin": false,
  "export_file_path": "export-check/proof.ndjson",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "unsafe_permit_all_axioms": false,
  "num_threads": 1,
  "stack_size_bytes": 268435456,
  "nat_extension": true,
  "string_extension": true,
  "pp_to_stdout": true,
  "print_axioms": true,
  "print_success_message": true
}
```

Pass the JSON filename as the sole argument to the new `target/release/nanoda_bin`. Tools count declarations differently. Agreement on an export does not independently establish correspondence of the input and cost model to the paper.
