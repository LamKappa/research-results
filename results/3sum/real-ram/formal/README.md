# Lean companion for Real 3SUM on the Additive Real RAM

**Evidence v2 for manuscript v1.** The additive Real RAM model in this **AI research candidate** charges each exact real addition, subtraction and comparison. Every doubling is counted. Control words and addresses stay short even when coefficients of stored reals require many bits. See the [paper](../paper.pdf) and [verification record](../verification.md) for the precise results, the fair-bit assumption and the limits of the model. These bounds do not transfer by this argument to a short-word Word RAM. No human proof review is claimed.

Begin with [Paper](RealT4/Paper.lean) for Theorems R and D and Corollary S, [PaperTime](RealT4/PaperTime.lean#L94) for their complete predicates and [PrescribedRam](RealT4/PrescribedRam.lean#L19) for Lemma P. The [entry file](RealT4.lean) lists the 31 declarations inspected in this revision.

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

There are 190 checksums, for 187 Lean modules and three configuration files. The build elaborates all modules. Running the entry file after the build displays each type and transitive axiom set. Each set should contain exactly `propext`, `Classical.choice` and `Quot.sound` in any order. Kernel replay should name each of the 187 project modules once. The SDK and imported dependencies are shared trust assumptions. The project checksum excludes package contents and generated files.

For the local checks, each reviewer used a fresh project directory and a private copy of the nine locked packages including their dependency caches. To split the clean build into two stages, run `lake --no-cache --wfail build RealT4.Main` before the full target. This first compiles the 170 unchanged modules used by the original entry. Both stages use the same locks. See [verification](../verification.md) for measured costs.

## From the running programs to the time bounds

| Question | Where to check |
| --- | --- |
| What fixes the answer and cost? | [Main](RealT4/Main.lean) and [EndToEnd](RealT4/EndToEnd.lean) prove the original finite bounds. [Input](RealT4/Input.lean), [Single](RealT4/Single.lean) and [Claims](RealT4/Claims.lean) specify the returned witnesses. |
| What is executed? | [Instructions](RealT4/Instructions.lean) erases the typed syntax. [BankStep](RealT4/BankStep.lean#L57) reduces an ALU operation to two four-field rows and one local update. [Execution](RealT4/Execution.lean) gives the RAM rules including control and frames. [Simulation](RealT4/Simulation.lean#L275) proves the cost comparison. |
| Can the cost select the output? | [Clock](RealT4/Clock.lean#L14) proves uniqueness even across different valid word limits. Classical choice projects the unique time for analysis. The control tree has no such primitive. [Hardware](RealT4/Hardware.lean) reserves room for the fixed code, words and offsets. [Workspace](RealT4/Workspace.lean) bounds addresses and allocations. |
| How do the ports work? | [Loader](RealT4/Loader.lean) exposes ordinary input scalars and list and pair tags. [Ports](RealT4/Ports.lean) records bit reads and serialized answers. [FreshBits](RealT4/FreshBits.lean) and [Drive](RealT4/Drive.lean) connect the cursor to the original program. |
| How is the expectation obtained? | [Fair](RealT4/Fair.lean) works on finite histories. [RamRates](RealT4/RamRates.lean) translates the squared mean and cubed deterministic cost into real inequalities. Its analysis imports are isolated in [RateImports](RealT4/RateImports.lean). |
| Which parts use different arguments? | [ProductPrice](RealT4/ProductPrice.lean) charges the input and establishes row and bucket order for P. [Pricing](RealT4/Pricing.lean) controls the randomized cleanup. [PaintPrice](RealT4/PaintPrice.lean) accounts for reuse of one tape in S. [Iterate](RealT4/Iterate.lean) proves deterministic progress. |

This package concerns an abstract RAM with real-valued registers. Building it checks the proofs. It contains no numerical performance benchmark. The original Lean code, additions and project configuration use Apache-2.0 within the [license scope](../LICENSE.md).

## Optional export checks

After building, the following commands in `formal/` export the same 31 names as the entry file. Use the checker binaries from the tested SDK. The two checks share one exported proof graph. They supplement the full module replay above.

```sh
set -eu
mkdir replay
set -- $(awk '$1 == "#print" && $2 == "axioms" {print $3}' RealT4.lean)
test "$#" -eq 31
lake env leanexport RealT4 -- "$@" > replay/proof.ndjson
leanchecker-paranoid --from-export replay/proof.ndjson
cat > replay/config.json <<'JSON'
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
JSON
nanoda_bin replay/config.json
```
