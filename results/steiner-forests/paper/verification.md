# Verification of Witness Exchanges for Steiner Forests with Component or Facility Budgets

**AI research candidate · steiner-forests/paper/v5 · 1 January 2027**

K1 and K2 concern component counts. F1 and F2 concern the facility budget and the exchanges used in its proof. No human proof review is claimed.

[Paper, version 2 (17 pages)](paper.pdf) · [TeX](paper.tex) · [Previous edition](https://github.com/LamKappa/research-results/blob/f84980d3aa6c6d157dbdd9f7e386a27a6d5000fd/results/steiner-forests/paper/README.md)

This revision changes the exposition only. The statements and arguments were compared with the preceding manuscript. The Lean sources, dependencies and computational evidence are unchanged. No new Lean build is claimed.

| Current file | SHA-256 |
| --- | --- |
| `paper.tex` | `cf347d2e31994ed55bd55433d04fbbff669ace06f1d8c959f76c0afa15395948` |
| `paper.pdf` | `3571177c384cbcf2366cb5797d4c316c2cab7c73ffe7e2252fba55ce9e1196bf` |

The identifiers K1, K2, F1 and F2 are retained. In the revised paper they correspond to [Theorem 1.1](paper.tex#L133), [Corollary 1.2](paper.tex#L145), [Theorem 1.3](paper.tex#L158) and [Theorem 1.4](paper.tex#L206). The component arguments occupy pages 7–11, balanced exchanges pages 11–14 and facility rounding pages 14–16. The [Lean guide](formal/README.md) gives the original page numbers.

## Earlier verification record

The checks, dates, hashes and manuscript locations below refer to [the preceding edition](https://github.com/LamKappa/research-results/blob/f84980d3aa6c6d157dbdd9f7e386a27a6d5000fd/results/steiner-forests/paper/verification.md) or the earlier versions identified there. The new text retains the same mathematical claims.

**AI research candidate · K1, K2, F1, F2**

No human proof review is claimed. OpenAI models working through Codex carried out the research, formalization and review. These are local checks on one host, with shared tooling and potentially correlated model judgments. There has been no formal peer review.

**Asset edition v4.** The [research path](research/route.md) adds a retrospective account. We checked its arrows, sources and local rendering against the published material and team records. The proof and execution checks below describe v2.

**Web edition v3.** The v3 update corrected the display of the K1 time bound. The v1 manuscript, v2 Lean project and [v2 verification record](https://github.com/LamKappa/research-results/blob/bcbbf0ba87a9de36fa03da0c368ec012781b7157/results/steiner-forests/paper/verification.md) remain the basis for the claims below. Neither v3 nor v4 reran the proofs.

## Scope

The [claim map](formal/README.md) and [statement file](formal/Steiner.lean) identify the Lean results supporting the four main statements. The [paper](https://github.com/LamKappa/research-results/blob/f84980d3aa6c6d157dbdd9f7e386a27a6d5000fd/results/steiner-forests/paper/paper.pdf) and [source](https://github.com/LamKappa/research-results/blob/f84980d3aa6c6d157dbdd9f7e386a27a6d5000fd/results/steiner-forests/paper/paper.tex) are the original [v1 files](https://github.com/LamKappa/research-results/tree/f945319d20729eb1b305760db42f7fb8f3b7b0bc/results/steiner-forests/paper). Their historical disclosure describes v1. The v2 review checked the conclusions using the variants documented in the guide. It does not certify every intermediate assertion or figure in the manuscript.

| Claim | Coverage |
| --- | --- |
| K1 | One deterministic machine and one polynomial degree for all legal precisions. The output gives infeasibility or a physical forest of exactly the requested count, a feasible chain dual, its recomputed value and the full LP comparison. |
| K2 | The attained unrestricted real partition relaxation and the optimum physical forest on any feasible instance with nonnegative real costs, including zero optimum. |
| F1 | A deterministic polynomial bound at each fixed precision. The budget remains an input. The decoded network serves all clients with at most that many sites. The total-price inequality uses both charges from the same optimum. |
| F2 | A partition of all prescribed blocks and a partition of all old edges. Every individual exchange against the original tree preserves size and red count. The group size is at most $p+1$ blocks. |

The computational claims concern explicitly listed vertices and edges with binary rational data. The machines start with the raw input on one tape and three blank tapes. A step can inspect and write one cell and move its head by at most one position. The time bound counts transitions through a halt with the complete answer on the first tape. Its numerical value supplies neither an input field nor a stopping signal. The proofs establish the existence of fixed finite transition tables. The release contains no materialized solver table and makes no performance claim for native Lean evaluation, compressed inputs or malformed words.

## Builds and review

The [replay command](formal/README.md#replay) uses Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The checks used macOS arm64, the nine pinned public dependencies and an empty project build directory. No research workspace or private Lean import is part of the distribution. The 17 Lean sources from [k-Sum-of-Steiner v3](https://github.com/LamKappa/research-results/tree/8a85d59cc5c37a9ad2bc7a1e7e98277c08f94094/results/steiner-forests/k-sum/formal) are unchanged. The additional 25 modules include the facility results and the time proofs for both models.

Three AI reviewers who had not implemented these proofs performed different checks.

- One wrote a checklist from the original manuscript before inspecting the implementation. The reviewer then froze 53 targets, including the 28 earlier checks and new checks for facilities, balanced exchanges and time. The targets included a separate integer-coordinate description of tape cells, one-step correspondence and preservation of input, output and halting. The local judge accepted the single-file projection and the reviewer repeated the check with the same frozen target and source. The 105 distinct theorem names in the audit had the same axiom reports after substituting the modular import for the single-file import.
- A second reviewer rebuilt the proposed modules in clean project directories and checked independent definitions for physical solutions, full LP and dual, service, total costs and grouped exchanges. The offline Lake build used isolated local copies of the pinned public packages and their compiled dependency cache. No project object files were supplied. The reviewer checked 2,869 source-indexed declarations. A separate model with four integer head positions and absolute cell addresses reproduced the transitions and halting configuration, including the final answer and the same bound on the number of steps.
- A third reviewer compared the source with the paper, looking for hidden computational advice, timing cutoffs, weaker quantifiers and mismatched cost or connectivity statements. That review concerned semantics alone.

The direct Lean and Lake builds used identical source bytes. The object files differed when the direct invocation omitted Lake's package identification. Type and declaration-body fingerprints and axiom sets agreed across 7,586 imported entries, covering all 2,869 source-indexed declarations. A third clean build by the implementation team supplied the module and package names to Lean. All 42 resulting object files then matched Lake byte for byte.

Only `propext`, `Quot.sound` and `Classical.choice` appeared as axioms. The source and the natural-language claims were compared by AI review. Kernel checks establish the formal declarations under the stated assumptions.

## Additional kernel checks

The implementation team used Lean's exporter on the 30 distinct named entry checks and their dependencies. lean4lean reported 31,981 checked declarations. The same stream passed `leanchecker`, `leanchecker-paranoid`, Nanoda and lean4lean. A second replay included the frozen targets and an independent set of definitions. A final replay also included the absolute-address tape simulation. This last export had 173 named roots, and lean4lean reported 32,337 checked declarations. All four tools accepted each intact export. They share an exporter and the Lean environment.

In a separate negative test, a copy of the export retained the type of `Paper.K1_original` but replaced its proof with that of `Paper.K1`. Neither Lean checker accepted it. Nanoda failed its definitional-equality assertion. On this malformed copy lean4lean encountered an error while displaying the failure. Its default diagnostic also reported the expected declaration type mismatch. None of the original source, positive export or project inputs was modified.

## Execution checks and practical limits

Small tests of the Lean word functions covered isolated terminals, duplicate names, a path of zero price, parallel physical edges, disconnected inputs, no clients and zero or large budgets. The positive-price facility seed test covered attainable and unattainable red counts and a feasible tree with two red edges naming one site.

The tests exercised parsing, selected branches, initialization and readback. The full positive-cost search was not run in these tests and the finite tables in the existence proofs were not extracted. Even the smallest precision height can produce impractical candidate lists. The general time and approximation claims depend on the mathematical proofs.

## Fixed files

The source paper was rebuilt with three passes of pdfTeX 1.40.29. The resulting 15-page PDF matched v1 byte for byte. All pages were rendered with Poppler and inspected. We checked the embedded fonts, destinations, metadata, figure paths and final build log. The [v1 verification record](https://github.com/LamKappa/research-results/blob/f945319d20729eb1b305760db42f7fb8f3b7b0bc/results/steiner-forests/paper/verification.md) documents the original manuscript checks.

SHA-256 values for the manuscript, statement file and proof project follow.

```text
9abd36f4acc2e3ecf392a0cc54378491779ba7d494bd812cfb0a880134425824  paper.tex
1e950959a83a3be161ef6d8cbfb43843854e82ddaef19d665628a714d93c65f6  paper.pdf
009be6bd75f2f0f00a755cc8fd617e2664d2abc01154fc34f2656293d81cacad  formal/Steiner.lean
ec9eafc0c08d7717224e25fe6f12dbee3fbcf65b9764a0e71e93aad7b8b0a9f3  42 Lean sources
eeb60877ceee8e7f38537aec439dc1f068d638e8e3b4f959cbd84416d2ab1c04  three Lake inputs
7b2a67b142ab3bdf804a26e9c99a3edef72bfc4f82082989d104ce947ba884a5  all 45 build inputs
2f37ad7ea95070efedfa240310ee5533e5541005988dd46089a070755120f7ea  single-file review projection
```

To reproduce the three aggregate digests, sort the relative paths under `formal/` as complete ASCII strings, with slash separators. For each path write its lowercase file hash, two spaces, the path and LF. Hash the resulting bytes. The three Lake inputs are `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. The documentation and any build directory are excluded.

For the single-file projection the review assembled the Lean modules in dependency order and removed internal imports. The modular checks used the actual source files. No private reviewer code is required for the public build.

<details>
<summary>Recompute the four project hashes with Python 3 from the formal directory</summary>

```python
from hashlib import sha256
from pathlib import Path
import re

base = """Network Physical Trees Exchange Relaxation Gap Routing Coloring
Witness Truncation Moves LocalSearch Partition Tape Readback Output""".split()
added = """Balance GroupedSearch ClientTrees RedMST SiteSolver SiteFormat
Scalars Language Lists Sizes Sets GraphTime Postorder Serialization ColorTables
ComponentTime FacilityTime Control BitStrings BitArithmetic Instructions
Stack Turing Transfer""".split()

def files(root, children):
    return [f"{root}/{c}.lean" for c in children] + [root + ".lean"]

def hash_set(paths):
    lines = (sha256(Path(p).read_bytes()).hexdigest() + "  " + p + "\n"
             for p in sorted(paths))
    return sha256("".join(lines).encode()).hexdigest()

def body(p):
    text = Path(p).read_bytes()
    return re.sub(rb"^import (?:KSum|Steiner)(?:\.[A-Za-z0-9_]+)*\n",
                  b"", text, flags=re.M).lstrip(b"\n")

src = files("KSum", base) + files("Steiner", added)
cfg = ["lean-toolchain", "lakefile.toml", "lake-manifest.json"]
for paths in (src, cfg, src + cfg):
    print(hash_set(paths))
print(sha256(b"\n".join(map(body, src))).hexdigest())
```

</details>
