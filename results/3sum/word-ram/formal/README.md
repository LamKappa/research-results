# Replaying the Word RAM proof

**3sum/word-ram/v1 · AI research candidate.** This proof concerns a deterministic, short-word integer Word RAM. No Real RAM register is used. The public statement is [Word3.word_ram_theorem](Word3/Theorem.lean#L13). For the scope and run evidence see [verification](../verification.md) and the [machine-readable summary](replay.json).

## Start here

The proof has two equivalent ways to read its resource guarantees.

1. [AllTargets.lean](Word3/AllTargets.lean#L12) proves [the finite program contract](Word3/Contract.lean#L128). The same output store, workspace and trace duration satisfy [two integer power inequalities](Word3/AllTargets.lean#L20). These include the case of zero input capacity.
2. [ReadJoint.lean](Word3/ReadJoint.lean#L10) uses those same witnesses. [OriginalRows.lean](Word3/OriginalRows.lean#L18) spells out the outputs as sums over a set of **original position pairs**. [RateReading.lean](Word3/RateReading.lean#L11) gives an explicit bit bound and converts the powers to real bounds for positive sizes. [Theorem.lean](Word3/Theorem.lean#L13) combines the results.

For the cost semantics, inspect [Machine.lean](Word3/Machine.lean#L52), [the rules for a run](Word3/Machine.lean#L86) and [Completion](Word3/Contract.lean#L104). Addresses and integer results must fit the stated bounds. The code has no instruction for accessing those bounds or a correctness specification. The cost of loading the input, clearing memory and reading the answers is an explicit addition to the cost of the zero-start run. A workspace bound includes the output. It need not be the smallest possible bound.

## Prepare a fresh copy

Use Python 3.10 or newer, Lean and Lake from [Lean 4.35.0](https://github.com/leanprover/lean4/releases/tag/v4.35.0), and a system with room for Mathlib and its build products. Commands below start in this `formal` directory on a Unix-like system. Use a fresh destination outside this directory. A local checkout containing the pinned upstream files permits offline assembly. Supply the path to **its `lean/` subdirectory**.

```sh
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LAKE_HOME
export LEAN_NUM_THREADS=1
export LC_ALL=C
proof_id=1b7a80f56ace3abc2e0fb171af89608f8cdaea5374660b8492c3c25ac8e40293
work=$(mktemp -d)
python3 -BI prepare.py --expect-lean "$proof_id" --from-source /path/to/openai-math/lean "$work/word3"
```

Without a checkout, replace the last command by the following. It retrieves just the explicitly listed public source files over HTTPS. An interruption or a byte mismatch stops preparation.

```sh
python3 -BI prepare.py --expect-lean "$proof_id" --fetch "$work/word3"
```

[prepare.py](prepare.py) checks all [article inputs](inputs.json) and the [upstream inventory](oai.json), and writes only the enumerated sources and project configuration. It does not run Lake. Expect 928 local source and build inputs, plus 251 verified upstream source files. The 928 comprise 924 modules below `Word3/`, one root file and three version or build files.

## Build and check

```sh
cd "$work/word3"
lake --version
lake --no-cache build Word3
lake env lean -DwarningAsError=true Word3.lean
lake env leanchecker -v Word3
lake env leanchecker -v OAI
```

The first Lake build needs the packages specified by [lake-manifest.json](lake-manifest.json). On a fresh installation allow access to their public repositories. To use Mathlib's binary cache, run `lake exe cache get` in the prepared project before the build. For an offline replay supply a matching, verified `.lake/packages` tree with the prebuilt external packages. Keep `.lake/build` absent before the first build. Avoid `lake update` since it can change locked revisions. The detailed local evidence distinguishes rebuilding the theorem from obtaining these dependencies.

[Word3.lean](Word3.lean) imports the public theorem and prints 38 transitive axiom reports. A zero process exit alone is insufficient. Inspect the names against that file and check that the reported sets are contained in `propext`, `Classical.choice` and `Quot.sound`, allowing an empty set. Check that the replay includes every module below `Word3` and the root itself, then all 251 upstream modules in the OAI prefix. This is a proof about a finite program. A code generator or a practical implementation of the asymptotic algorithm is outside the package.

## What is locked

- [lean-toolchain](lean-toolchain) selects `leanprover/lean4:v4.35.0`. [lakefile.toml](lakefile.toml) and the lock select [Mathlib 56a00585](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) and its transitive packages.
- [OpenAI Math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean) is pinned to `d8a83e95f2784780115951f4e26343f0de305676`. Only the required source closure is assembled. The upstream project targets Lean 4.34.1. This package checks the listed sources with 4.35.0 without using the upstream build scripts. See [notices](../licenses/NOTICE.txt).
- The SHA-256 of [inputs.json](inputs.json) is the proof identifier above. It is a sorted mapping from paths including the prefix `formal/` to lowercase SHA-256 values, UTF-8, two-space JSON indentation and a final LF. For the root-relative check, sort the same paths after removing `formal/` and hash the lines `<digest>  <path>` with two spaces and a final LF on each line. The expected value is `c1e812c6c024e2ce9e29a358158a4b245a04a36d59285b4642eec3aa623d6d03`.
- The upstream and helper files have separate SHA-256 values. [oai.json](oai.json) has `8d41683aa0bb01f6434d1a55c7f5e3936240fc79873bfed64a49076dfaac865f` and [prepare.py](prepare.py) has `e84bea0542bf3e6fbf6a2328ccc876f8befa5f201522711b6e3e1383487d9d85`. The proof identifier excludes them, [the replay summary](replay.json) and the reader documentation.

## Reading the implementation

[MainBoot](Word3/MainBoot.lean#L43) connects the zero store to [MainFinish](Word3/MainFinish.lean#L31). The [carry sweep](Word3/MainTour.lean#L84) invokes [one carry](Word3/MainOne.lean#L52), including [selection](Word3/RankSelectionRun.lean#L29), [weighted column production](Word3/MainProduce.lean#L67) and [resolution](Word3/ResolveTurn.lean#L118). The [direct branch](Word3/Fallback.lean) handles a fixed finite set of small sizes. [MainLarge](Word3/MainLarge.lean#L17) and [Wrap](Word3/Wrap.lean#L77) join the two branches. Intermediate interfaces quantify over subroutines. Their implementations are supplied along this chain.

Three terminology details help when reading individual files. The name `C5` labels the exact score decoder. In [RankTail](Word3/RankTail.lean) the integer score called `total` already includes the binary scaling, as does the paper's displayed return score. In [ResolveChain](Word3/ResolveChain.lean) and [ResolveChoose](Word3/ResolveChoose.lean), “real register” in a comment means an actual machine slot holding a bounded integer. All operational stores have type `Nat → Int`. Real numbers in the geometry or rate proofs are never operands of the instruction tree.
