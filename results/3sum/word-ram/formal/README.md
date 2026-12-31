# Lean replay for integer 3SUM on the Word RAM

**3sum/word-ram/v2 · AI research candidate.** The deterministic Word RAM has bounded signed integer words. It has no Real RAM instructions. Start at the [three-list and single-list theorems](BOne/WordRAM.lean#L20) and the [expanded statements](BOne/Concrete.lean#L17). The [combined theorem](BOne/Verification.lean#L17) also includes the independent grid program and source-layout interpretation.

[Article](../paper.pdf) · [Scope of verification](../verification.md) · [Machine-readable replay summary](replay.json) · [Distribution terms](../LICENSE.md)

## Assemble a clean project

Use Python 3.10 or newer, Git and the [Lean 4.35.0 toolchain](lean-toolchain), Lean commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The checkout of this result contains 739 BOne and 580 Word3 source files. The other 326 files come from the `lean/` directory of [OpenAI Math at the indicated commit](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean). Their names and SHA-256 values appear in [oai.json](oai.json). We use those individual files with our own toolchain. The upstream project targets 4.34.1.

Start **in this formal directory**. Use a fresh location outside the result tree. If the upstream revision is already available, set `oai` to its `lean/` directory and omit the Git commands.

```sh
set -eu
here="$PWD"
work=$(mktemp -d)
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LAKE_HOME
export LEAN_NUM_THREADS=1
revision=d8a83e95f2784780115951f4e26343f0de305676
git init -q "$work/library"
git -C "$work/library" remote add origin https://github.com/openai/math.git
git -C "$work/library" config remote.origin.promisor true
git -C "$work/library" config remote.origin.partialclonefilter blob:none
git -C "$work/library" fetch --no-tags --depth=1 --filter=blob:none origin "$revision"
git -C "$work/library" restore --source=FETCH_HEAD --worktree -- lean/OAI
oai="$work/library/lean"
python3 -BI prepare.py "$work/proof" --oai "$oai"
python3 -BI prepare.py "$work/proof" --check
```

The [assembler](prepare.py) reads [inputs.json](inputs.json), verifies both manifests, checks every selected source and writes a new self-contained source tree with 1,645 modules and three configuration files. It runs no upstream script and makes no network request. Its check mode excludes the generated `.lake` directory. Check both the assembled digest and the separately pinned dependencies.

## Rebuild and replay

Use the matching version of Lake. The [manifest](lake-manifest.json) locks Mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679` and fixes the transitive packages. With network access, let Lake obtain those dependencies. To use the Mathlib cache, run `lake exe cache get` inside the prepared tree before the build. For an offline build, supply a matching local copy of `.lake/packages` including the public build caches. Start with no `.lake/build` for the project itself. Keep the existing lock and use the explicit `+BOne.ReviewB1` target.

```sh
cd "$work/proof"
lean --version
lake --version
lake --no-cache build +BOne.ReviewB1 > "$work/build.log" 2>&1
python3 -BI "$here/prepare.py" "$work/proof" --check
python3 -BI "$here/check_log.py" "$work/build.log" --cold
lake --no-cache env leanchecker --fresh -v BOne.ReviewB1
```

Require zero exit status for each command. On failure inspect the build log. Expect 85 reports for 84 distinct names, including one empty axiom set. [check_log.py](check_log.py) compares the build lines, source locations, declaration names and allowed axioms. It cannot authenticate a log or check mathematical meaning. The kernel replay in the last line starts from an empty environment and can be memory intensive. It submits safe declarations from the imported environment to the **same** Lean kernel. The separate axiom checks are essential. Standard axioms used by the results are confined to `propext`, `Classical.choice` and `Quot.sound`, with built-in quotient primitives.

For per-module replay against each module's imports, use the three commands below. This can take hours. Compare the reported names with the prepared files in all three directories.

```sh
lake --no-cache env leanchecker -v BOne
lake --no-cache env leanchecker -v Word3
lake --no-cache env leanchecker -v OAI
```

The two profiles describe the scopes of the independent rebuilds. G02, the default, contains every input of F01 unchanged. To reproduce F01 on its own, use a second new directory, add `--profile F01` to both preparation commands and to the log checker, and use the build target `+BOne.Replay` and replay target `BOne.Replay`. Expect 1,625 modules and 21 reports for 20 names. The [summary](replay.json) lists the 20 files excluded from F01. Separate non-author reviewers ran the three prefixes for F01 and the 20 additional modules for G02. The whole-environment replay above was an additional source-side check on the combined version.

## Input identities

SHA-256 is used for byte identity. The first row hashes [inputs.json](inputs.json), a UTF-8 JSON map from `formal/` paths to lowercase SHA-256 values, with sorted keys, two-space indentation and a final LF. The three remaining rows hash lines of the form `digest  path` with two spaces and a final LF per line, sorted by path relative to the relevant project root. The last two include the selected external OAI sources.

| Scope | SHA-256 |
| --- | --- |
| Distributed Lean and Lake inputs, 1,322 files | `8ca0c18f9fde69e90b3c582e20ef364bbdd4e8ce48b4f0bedc7b0f87e3823efa` |
| Same files, path relative to formal | `f5a00b482a8fa41be02744745bf905e75bdb259b266d7e7c399143626feb08d2` |
| Assembled F01, 1,628 files | `8543b8b7356bfaa50b64e11ce28d5500e943dff31df9ce87a400256969ec2143` |
| Assembled G02, 1,648 files | `0145c635c1d741d4266d673753d8d93002888da7e8d8c1e22face88c1739f60d` |

The helper and metadata hashes are outside the Lean digest. The SHA-256 of `oai.json` is `efefff1da0d46864bc433396ce885aff72c5bf18877829ab25a3d783836b360a`. The [summary](replay.json) binds both Python helpers separately. The proof package has three known upstream compatibility warnings, two deprecations and a generated auxiliary name.

## Following the proofs

- [Machine instructions](Word3/Machine.lean#L18) and [original rows](Word3/OriginalRows.lean#L18) are shared with [v1](https://github.com/LamKappa/research-results/tree/5de31f8b0dc3a2e689ed0e41ffabee319def5695/results/3sum/word-ram). `Word3.Solves` retains the earlier rates. The present rates are in `BOne.Verified.OnThree` and `BOne.Verified.OnSingle`. A “real register” in an inherited code comment means an actual storage slot, of type `Int` and subject to the word bound.
- [Closed](BOne/Closed.lean#L15) supplies the hypotheses in the earlier conditional interfaces. [RankToRAM](BOne/RankToRAM.lean#L15) selects integer tables and devices. [SolveSheets](BOne/SolveSheets.lean#L17) attaches the same grid evaluator to materialized input layers, and [MainLarge](BOne/MainLarge.lean) and [SwitchBudget](BOne/SwitchBudget.lean) account for the branches. Auxiliary declarations in [Caller](BOne/Caller.lean) alone leave premises open.
- [Masks](BOne/PaintJobs.lean), [charged child runs](BOne/ChildPaid.lean), [row identities](BOne/SingleRows.lean) and [the outer program](BOne/SingleProgram.lean) handle a single list. [GridTheorem](BOne/GridTheorem.lean#L18) and [TwoOrders](BOne/TwoOrders.lean#L27) describe the additional interfaces. There is no extracted practical solver.
