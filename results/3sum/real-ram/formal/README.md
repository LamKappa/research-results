# Lean companion for Real 3SUM on the Additive Real RAM

The Real RAM model in this **AI research candidate** charges each exact real addition, subtraction and comparison. Every doubling is counted. Control words and addresses stay short even when coefficients of stored reals require many bits. See the [paper](../paper.pdf) and [verification record](../verification.md) for the precise results, the fair-bit assumption and the limits of the model. No human proof review is claimed.

## Rebuild from the fixed inputs

Start in a fresh copy of this directory, with Git and Lean 4.35.0 including Lake on the executable path. The [toolchain selector](lean-toolchain) is `leanprover/lean4:v4.35.0`. With elan, install this toolchain first. Its Lean commit is `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The [configuration](lakefile.toml) requires Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Keep the [Lake manifest](lake-manifest.json) intact. The nine Git entries have full commit IDs in `rev`, including transitive requirements whose original `inputRev` names a branch.

```sh
set -eu
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
export LEAN_NUM_THREADS=1 LAKE_NO_CACHE=1 MATHLIB_NO_CACHE_ON_UPDATE=1
shasum -a 256 -c SHA256SUMS.txt
lake --no-cache --wfail build RealT4
lake env lean RealT4.lean
lake env leanchecker -v RealT4
shasum -a 256 -c SHA256SUMS.txt
```

On Linux, `sha256sum -c SHA256SUMS.txt` can replace each checksum command. Network access is needed to acquire missing upstream sources. Lake can use the Git locations and revisions recorded in the manifest. For a fully local run, pre-provision each Git checkout at `.lake/packages/<name>` with the matching origin URL and exact commit from the manifest. No outer Lake project, additional library path, generated dataset, numeric input or random seed is required. Do not regenerate the lock with `lake update`.

The source and independent runs used this build and replay sequence with private local copies of the pinned packages and their Lean caches. An additional run started from only the nine local Git commits and the installed SDK. It built the imported external modules first in groups to limit contention, then used the same project commands. Acquisition over a live network and rebuilding the SDK were outside these checks.

Expect 174 checksum lines, one for each of 171 Lean files and three configuration files. The build must succeed without project warnings. The [entry file](RealT4.lean) displays seven types and their transitive axioms. Each audited set is `propext`, `Classical.choice` and `Quot.sound`, up to order. The last Lean command replays the 171 project modules with the Lean kernel. It treats imported dependencies as already loaded. The development formalizes real-valued machine semantics. Running these checks verifies proofs, with no floating-point implementation or solver benchmark involved.

## Reading the program and the claims

Names below are relative to `RealT4`. Start at [Main](RealT4/Main.lean), [EndToEnd](RealT4/EndToEnd.lean), [Input](RealT4/Input.lean), [Single](RealT4/Single.lean) and [Claims](RealT4/Claims.lean). The logical index of an input family and its budget are proof data. The program's input and instructions are specified separately.

| Question | Definitions and proof starting points |
| --- | --- |
| Which operations are available? | [RAM](RealT4/RAM.lean) defines `Gate`, `Code` and `Runs`. [Compiler](RealT4/Compiler.lean) packages a fixed code tree, exponent and universal run certificate. |
| Where are costs tied to actual output? | [Physical](RealT4/Physical.lean), [PhysicalFlow](RealT4/PhysicalFlow.lean) and [PhysicalRun](RealT4/PhysicalRun.lean) execute on an initially empty store. [Materialize](RealT4/Materialize.lean) reads and charges the answer stream. |
| Which program computes prescribed entries? | [Prescribed](RealT4/Prescribed.lean) and [PhysicalAP](RealT4/PhysicalAP.lean) cover `AP.multiply` and its returned pointer. [APCost](RealT4/APCost.lean) records the finite budget. |
| How are the searches batched? | [JoinCompiler](RealT4/JoinCompiler.lean), [WindowCount](RealT4/WindowCount.lean), [PairIdentity](RealT4/PairIdentity.lean) and [PairCompiler](RealT4/PairCompiler.lean) implement one- and two-point counts. |
| How is randomness charged? | [Expected](RealT4/Expected.lean) and [Pricing](RealT4/Pricing.lean) control the last rounds. [Flip](RealT4/Flip.lean), [FreshBits](RealT4/FreshBits.lean) and [Drive](RealT4/Drive.lean) connect sequential bit reads with the finite sum of costs. |
| How do deterministic cuts stay usable? | [Threshold](RealT4/Threshold.lean), [HeavyPoint](RealT4/HeavyPoint.lean), [Bridge](RealT4/Bridge.lean), [Endpoints](RealT4/Endpoints.lean) and [Iterate](RealT4/Iterate.lean) prove the scale, gap and progress statements. |
| How are original positions enforced? | [Colour](RealT4/Colour.lean) separates distinct indices. [GatherHits](RealT4/GatherHits.lean) collects only genuine hits. [PaintPrice](RealT4/PaintPrice.lean) accounts for shared random bits. |

## Optional proof export

These supplementary checks use tools bundled in the tested Lean SDK. Run from this directory after the project build. Choose a new output directory for each attempt.

```sh
set -eu
mkdir replay
lake env leanexport RealT4 -- \
  RealT4.real_three_sum_las_vegas \
  RealT4.real_three_sum_single_las_vegas \
  RealT4.real_three_sum_deterministic \
  RealT4.real_three_sum_single_deterministic \
  RealT4.AP.physical RealT4.target_iff RealT4.distinct_iff > replay/proof.ndjson
leanchecker --from-export replay/proof.ndjson
leanchecker-paranoid --from-export replay/proof.ndjson
lean4lean --import replay/proof.ndjson
con-leche --verified --jobs=1 replay/proof.ndjson
con-ron --verified --jobs=1 replay/proof.ndjson
```

For Nanoda, from the same directory use the following configuration. The path is relative to the process working directory.

```sh
cat > replay/check.json <<'EOF'
{
  "use_stdin": false,
  "export_file_path": "replay/proof.ndjson",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "unsafe_permit_all_axioms": false,
  "num_threads": 1,
  "nat_extension": true,
  "string_extension": true,
  "pp_to_stdout": true,
  "print_axioms": true,
  "print_success_message": true
}
EOF
nanoda_bin replay/check.json
```

The export focuses on these seven roots and their dependencies. A successful checker process does not by itself identify which theorem was checked. Inspect the entry types and the exported names, and compare with the [claim map](../verification.md). Tools count declarations differently and share one export path. See the [license map](../LICENSE.md) for the software and documentation terms.
