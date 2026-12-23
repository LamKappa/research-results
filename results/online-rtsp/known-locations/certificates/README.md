# Restoring the Lean sources

This is the source kit for [A 2.19-Competitive Algorithm for Closed Online TSP with Known Locations](../README.md). The [verification guide](../verification.md) explains the mathematics, the separate proof checks and their scope. Run these commands from the directory containing `formal/` and `certificates/`.

## One command for the complete source tree

```sh
python3 -IB certificates/restore.py build ../rtsp-proof
```

Choose a fresh output name with a writable parent, separate from the input. The script checks the input, emits 1,380 modules into a temporary directory, checks the **whole** tree and then installs it under the chosen name. Treat the kit as source code. Review it and compare it with a fixed copy before running it. Changing the program together with its expected hashes defeats local comparisons.

Use Python 3.11 or newer with standard library modules and assertions enabled, a writable temporary directory and at least 2 GiB of free space for restoration. No network, solver, Lean package cache or old build is needed. The default path uses a local C11 compiler named `cc` with signed `__int128` support, an eight-byte signed long long and the ability to load a temporary shared library on macOS or Linux. The slower command below uses Python integers throughout. It is an alternative first command, with its own fresh destination.

```sh
python3 -IB certificates/restore.py build ../rtsp-proof-alt --python
```

To check the distributed input alone or to repeat the complete source check **before** compiling, use

```sh
python3 -IB certificates/restore.py inputs
python3 -IB certificates/restore.py check ../rtsp-proof
```

The second command expects precisely the expanded sources and three configuration files. It rejects additional files, including Lake output. Keep the distributed directories clean. To check the proof, start with the freshly restored tree, the installed toolchain `leanprover/lean4:v4.35.0` and a clean environment without a project-specific `LEAN_PATH`.

```sh
cd ../rtsp-proof
LEAN_NUM_THREADS=1 lake --no-cache --wfail build +Candidate
```

Specify `+Candidate`. The unchanged [workspace configuration](../formal/lakefile.toml) names `Research` as its default target. Only the explicit entry [Candidate.lean](../formal/Candidate.lean) issues the final queries on [SealD](../formal/Candidate/SealD.lean). Budget many hours and extra storage for Lean. See [verification](../verification.md) before starting. The source check performs no theorem proving.

## What the generator does

* [decisions.py](decisions.py) reads [Routes.lean](../formal/Candidate/Routes.lean) and the `Offers` modules. It follows each edge or time split in preorder, decodes the regimes and pairs each menu with the ordered subsets it must handle. [records.py](records.py) decodes each list of 96-bit action and multiplier records, then checks that packing it again gives the original integer.
* [formulas.py](formulas.py) supplies the rational pricing functions. [tables.py](tables.py) builds coordinates, directions and expressions for Lean. [compile_rows.py](compile_rows.py) uses those inputs to write 268 `CatalogD` modules for price expressions and 57 `FormsD` modules for reusable parts of the domains. Directly supplied proofs cover the small cases. [splits.tsv](splits.tsv) gives the inclusive ranges of leaf indices for 1,055 `RealD` proof modules. It fixes file boundaries only.
* Each support bound is evaluated at the required vertices and directions. The program forms the weighted sums, checks their strict sign and emits the corresponding Lean proof terms. A shared support must have the equality evidence required by its new use. The generator checks that no outstanding leaf remains. Lean checks the resulting terms against the original rational inequalities and their connection to the algorithm.
* The only optional native routine is [dot16.c](dot16.c). For each point it maximizes a 16-coordinate integer dot product over rows, adds the rounding allowance and rounds up after division. At coordinate bound $M=256\cdot 10^{14}$ the absolute sum is at most $16M^2<2^{114}$. Even adding $16(2M+1)$ fits a signed 128-bit integer. A range check precedes conversion to a signed 64-bit result. This argument concerns that loop alone. Lean uses unbounded integers for certificate checking.

## Which identity is which?

All digests use SHA-256. The input maps have relative POSIX paths as keys and lower-case hex file digests as values. Text serialization is UTF-8 with sorted keys and no ASCII escaping. Bytes, paths and case matter. Do not convert line endings.

| Object | File count | Digest |
| --- | ---: | --- |
| Hosted Lean and configuration inputs, paths beginning with `formal/` | 2,062 | `33ecf3546b16f4d5959c94104888de5a105efbc842e6fa9fe20ff01da96cd754` |
| Expanded map as stored in [sources.json](sources.json), relative to the build root | 3,442 | `9fdef4f33bd70e9f53659d5ab056512c2aa376169c2f2e488a7e6c39121c3f6f` |
| Same expanded map, compact canonical JSON | 3,442 | `2ccc427df3de8a3617055c1725dc29ca81689dc81fdc1d49a90564ecc0bf7640` |
| Expanded map with `formal/` prepended to **all** keys, for like-for-like comparison | 3,442 | `89ba682dd09a665a68430cb8d105da13748a27eaab99238172dcadf4b84c9d2e` |

The first, second and fourth rows use Python `json.dumps` with `indent=2` and one final LF. The third uses `separators=(",", ":")` with no final LF. The first row covers 28,863,717 bytes and excludes generator code, documentation and the generated files. Only the expanded tree has 1,097,809,340 bytes and can be compared to the complete proof build.

[restore.py](restore.py) also checks the import graph. Its compact JSON maps every build path, including the three configurations, to the list of direct imports in source order. Its digest is `b7ada0e087f6520c3cb6c2fc45d3a5a2ae7053640f172079fbd7e449b1f5f349`. The entry reaches 3,439 Lean files with 51,964 direct import statements. The only explicit import outside the local modules is `Std`. The graph check supplements the exact byte check. Only a Lean build elaborates the imports.

## Failure tests

```sh
python3 -IB certificates/test_restore.py
```

Run this from the original distribution root. It uses the C path and needs a temporary filesystem that allows symbolic links. It changes only a temporary copy. A quick run with `--quick` checks altered inputs, a changed path, an extra object, a link, a pre-existing destination, the native arithmetic guard and 80 exact comparisons with Python. The complete test also rebuilds the tree and checks that both a modified proof and a missing proof are rejected. Allow space for a second copy if you have already restored the proof.

The reconstruction code and programs for these tests are distributed under [Apache-2.0](../licenses/Apache-2.0.txt). See the [rights and attribution note](../LICENSE.md) for data and documentation.
