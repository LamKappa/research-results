# Lean companion for Integer Min-Plus Convolution with Unbounded Integer Registers

**AI research candidate, version 1.** The binary interface and finite accounting are for Theorem A. The Word RAM exclusion and the paper simulation in Section 7 apply. No human proof review is claimed.

- [The abstract machine and the endpoint](MinPlus/Machine.lean) have no input promises. [The cost formula](MinPlus/Endpoint.lean) and [the output predicate](Signed.lean) give its meaning.
- [Ten transitive axiom checks](MinPlus.lean) include the endpoint, the prescribed product and the bound on the number of states. [Verification](../verification.md) identifies each coverage limit.
- [Terms and credits](../LICENSE.md) identify the reused Apache-2.0 closure.

## Rebuild

Use Lean 4.35.0 with Lake and Git. The tested SDK commit was `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The [package file](lakefile.toml) pins Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679`. All nine external revisions are fixed in [lake-manifest.json](lake-manifest.json). Preserve the lock. To work offline, put matching Git checkouts at `.lake/packages/<name>` using each locked origin and revision. Otherwise allow Lake to obtain missing upstream dependencies. Avoid inherited Lean search paths.

Run from this directory. The first build is the substantive check. Checking the entry file alone relies on already built modules.

```sh
set -eu
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT
export LEAN_NUM_THREADS=2 LAKE_NO_CACHE=1 MATHLIB_NO_CACHE_ON_UPDATE=1
shasum -a 256 -c SHA256SUMS.txt
lake --no-cache --wfail build MinPlus
lake env lean MinPlus.lean
for name in RealT4 Diagonal Merge Signed Bridge IntegerAP IntegerPrice MinPlus
do
    lake env leanchecker -v "$name"
done
shasum -a 256 -c SHA256SUMS.txt
```

On Linux one may use `sha256sum -c`. Expect 73 input checks, 70 project modules replayed once each and ten axiom sets containing only `propext`, `Classical.choice` and `Quot.sound`. The program models indexed memory with mathematical heaps. Its fixed upstream instruction tree uses noncomputable definitions. Building the project checks proofs. It does not compile a native numerical solver.

## Optional export check

In addition to module replay, the source review used the following commands in the tested SDK. Use a fresh directory for the output. These tools share the export and the chosen roots. Verify the names and statements as well as the exit codes.

```sh
mkdir replay
lake env leanexport MinPlus -- \
  MinPlus.Wire.verified MinPlus.Wire.volume_sq MinPlus.end_to_end \
  IntegerAP.certified IntegerAP.priced MinPlus.Frame.raw \
  MinPlus.Frame.loop_ok MinPlus.Signed.outputs_ok \
  RealT4.AP.physical RealT4.AP.prescribed > replay/proof.ndjson
leanchecker --from-export replay/proof.ndjson
leanchecker-paranoid --from-export replay/proof.ndjson
lean4lean --import replay/proof.ndjson
con-leche --verified --jobs=1 replay/proof.ndjson
con-ron --verified --jobs=1 replay/proof.ndjson
cat > replay/check.json <<'JSON'
{"use_stdin":false,"export_file_path":"replay/proof.ndjson","permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"unsafe_permit_all_axioms":false,"num_threads":1,"nat_extension":true,"string_extension":true,"pp_to_stdout":true,"print_axioms":true,"print_success_message":true}
JSON
nanoda_bin replay/check.json
```

The installed SDK binaries must be on the executable search path. Counts may differ between checkers because they treat the exported declarations differently.
