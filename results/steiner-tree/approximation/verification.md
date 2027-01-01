# Verification of A 1.385-Approximation for Steiner Tree

**AI research candidate · steiner-tree/approximation/v6 · 1 January 2027**

The 1.385 guarantee concerns the hypergraphic partition LP. No human proof review is claimed.

[Paper, version 3 (27 pages)](paper.pdf) · [TeX](paper.tex) · [Previous edition](https://github.com/LamKappa/research-results/blob/dd4a88a081edc876e56415346d689b4650221f88/results/steiner-tree/approximation/README.md)

This revision changes the exposition only. The statements and arguments were compared with the preceding manuscript. The Lean sources, dependencies and computational evidence are unchanged. No new Lean build is claimed.

| Current file | SHA-256 |
| --- | --- |
| `paper.tex` | `635d755d0274de1dd1abe68552b6012cde62355f25fa2811cedeacbe75c43b93` |
| `paper.pdf` | `1ccdd2fb8ee855f3bfcd01fe25abb318bb8bba5be15e75081526f78044b2ee5f` |

[Theorem 1.1](paper.tex#L155) on page 3 and [Proposition 3.1](paper.tex#L313) on page 5 correspond to the earlier Theorem 1 and Proposition 2. Equations (23), (24) and (27) are now (7.6), (8.1) and (8.4). The comparison with concurrent work is on [page 26](paper.pdf#page=26).

## Earlier verification record

The checks, dates, hashes and manuscript locations below refer to [the preceding edition](https://github.com/LamKappa/research-results/blob/dd4a88a081edc876e56415346d689b4650221f88/results/steiner-tree/approximation/verification.md) or the earlier versions identified there. The new text retains the same mathematical claims.

**Web version 5.** The paper is unchanged from GitHub v2 and [Hexagon 2612.02662v1](https://hexagonmath.org/2612.02662v1). This update documents the research path.

## Web version 3

**GitHub display fix only.** The 25-page paper, recommended citation and verification record remain those of GitHub v2.

## Scope of the checks

**AI research candidate · 16 December 2026.** No human proof review is claimed. OpenAI models working through Codex performed the checks described here. Independent AI readers did not participate in the derivation. They used the same computing environment and may share reasoning errors.

The main entry is [`ST.Bare.with_full_columns`](formal/ST/Addendum/Readback.lean#L48). Read it together with [`Execution`, `Output` and `Quality`](formal/ST/Addendum/Specification.lean) and [`ST.Full.equal`](formal/ST/Addendum/FullEquality.lean#L91). The [build target](formal/ProofBundle.lean) also exposes `steinerTree1385 : ST.Main`. That shorter theorem uses a different header convention. Use the bare entry for the paper's input and the comparison to both LP minima.

## Version 5 research record

The [AI research path](research/route.md) draws on project records. We checked the changes against the published argument and the [two dependencies on the forest paper](README.md#dependencies) against the cited sources and their uses here. The error concerned a candidate before the first release.

Only the web documentation changed. The paper, checker, certificate and 235 Lean source and configuration files match GitHub v4 byte for byte. The verification scope is unchanged. We did not recompile the paper or rerun the checks on the proofs.

## Version 2 review

This related-work revision retains the mathematics of [version 1](https://github.com/LamKappa/research-results/tree/86493b8f66c23894fd6d36a52114b121601a4ba9/results/steiner-tree/approximation). It adds a pointer on p. 2, fixed links to this paper's existing Lean sources on p. 23, a comparison on p. 24 and a version note and reference [14] on p. 25. The statements, proofs, equations, figures and prior reference numbers are unchanged. Theorem 1 and Proposition 2 have the same hypotheses, outputs and formal support as in v1.

The reference point for the comparison is [Hajiaghayi and Hajiaghayi, arXiv:2612.21415v1](https://arxiv.org/abs/2612.21415v1). See their Figure 1 and Sections 4–6 for the shared exchange, Sections 7–9 and (37) for the component bound, and (50)–(51) for the comparison with the integral optimum. Their Section 11 reports a one-sided bound for a separate manuscript. We did not locate a public text of that manuscript in the sources checked on 16 December 2026. The [authors' repository](https://github.com/hajiaghayi/Steiner/tree/17d86c2bd400b7b0dace98f335a517a54ee3d532) contains separate Lean materials. The README of `SteinerTreeLean_2026-12-13.zip` excludes the stronger saving mentioned in Section 11 from that formalization. For the external Lean materials we inspected the public theorem statements and documentation. We did not run or certify either external development.

The comparison, references, dates and numerical conversions were checked by the source AI and by an AI reader uninvolved in the revision. The arXiv submission date and the release date in the [v1 release record](https://github.com/LamKappa/research-results/releases/tag/steiner-tree/approximation/v1) describe separate events. No inference about discovery order is made.

## Exact material

| Object | SHA-256 |
| --- | --- |
| [Manuscript, 25 pages](https://github.com/LamKappa/research-results/blob/dd4a88a081edc876e56415346d689b4650221f88/results/steiner-tree/approximation/paper.pdf) | `dc61a6b64505b497eb093b0f22b8f1723376b95fc4d76b4ffb8903c081a205db` |
| [Source](https://github.com/LamKappa/research-results/blob/dd4a88a081edc876e56415346d689b4650221f88/results/steiner-tree/approximation/paper.tex) | `c975b04fef6fdad545a44ecb4bfdce9e90f3370ccc264eb1fdc68cf36ee7fc98` |
| [Finite checker](check_certificate.py) | `bda0cb57ea191a897ecabf9da51afae49f1a153cf3df55c05688611707e97377` |
| [Lean project](formal), including its lock | `4245013285ba63aa824ffd564abcdc99bc60fe1f5aee9cf73ad79e226e1e8429` |
| Sorted checksums relative to `formal/` | `4c7cdcd82d74e99104b130052f42ae2f013008ceaaba6ef48edfd335c69237da` |

In the entry directory, before building, use this Python 3 snippet to compute the last two hashes. All 235 files in the clean `formal/` directory are inputs. There are 232 Lean sources and three configuration files.

```sh
python3 -BI - <<'PY'
import hashlib, json
from pathlib import Path

def sha(data):
    return hashlib.sha256(data).hexdigest()

base = Path('formal')
files = sorted(p for p in base.rglob('*') if p.is_file() and '.lake' not in p.parts)
assert len(files) == 235 and all(not p.is_symlink() for p in files)
items = {p.as_posix(): sha(p.read_bytes()) for p in files}
print(sha((json.dumps(items, sort_keys=True, indent=2, ensure_ascii=False)+'\n').encode()))
lines = {p.relative_to(base).as_posix(): items[p.as_posix()] for p in files}
print(sha(''.join(f'{lines[k]}  {k}\n' for k in sorted(lines)).encode()))
PY
```

For v2 we compared all 244 paths with the v1 release. The only changes are `paper.tex`, `paper.pdf`, `README.md`, `verification.md` and version identifiers or their links in `LICENSE.md` and `NOTICE.txt`. The 235 Lean and configuration inputs matched the independently checked file list exactly. The Python checker and both license texts are byte-identical as well. The [v1 verification record](https://github.com/LamKappa/research-results/blob/86493b8f66c23894fd6d36a52114b121601a4ba9/results/steiner-tree/approximation/verification.md) supplies the clean builds, axiom checks and supplementary proof replays below. There was no new Lean build or kernel replay for this revision.

## Reading the statements

One program and one exponent are chosen before any input. [`ST.Bare.bits` and `answer`](formal/ST/Addendum/Binary.lean) define the three-field input word and the single answer. The theorem covers every valid record list, including non-reduced fractions, and arbitrary finite graphs recoded by any two bijections on vertices and edges. The time bound covers the program producing that very word. Success fixes a duplicate-free ordered list of original edge IDs. [`ST.Bare.compare`](formal/ST/Addendum/Readback.lean#L24) identifies any successful decoding with that list by injectivity.

| Claim in the paper | Formal coverage and where to start |
| --- | --- |
| Theorem 1, pp. 1, 21–22 | [`ST.Bare.direct`](formal/ST/Addendum/Direct.lean) and `ST.Bare.with_full_columns` give rejection iff infeasible, the empty and singleton outputs, actual tree connectivity, cost for zero and positive optimum, and both fractional comparisons on one output. See [`ST.Tree` and `vertices`](formal/ST/Target.lean), [the numerical bound](formal/ST/Bounds.lean) and [output recovery](formal/KSum/Routing.lean). |
| Proposition 2, p. 3 | [`ST.Full.SameLP`](formal/ST/Addendum/FullModel.lean) and `ST.Full.equal` prove both cost-nonincreasing conversions and attainment on feasible graphs for nonnegative real costs. See [decomposition](formal/ST/Addendum/Decompose.lean), [partitions](formal/ST/Addendum/Blocks.lean) and [subset pricing](formal/ST/Addendum/Textbook.lean). Algorithmic inputs still use rational costs. |
| Section 4, pp. 4–5 | [`ST.Enumerate.generate_eq` and `solve_eq`](formal/ST/ListAll.lean) identify explicit finite tables and the bounded search with the mathematical algorithm. [`ST.Problem.stop`](formal/ST/Stop.lean) establishes the stopping condition. |
| Lemmas 5–6, pp. 6–7 | [`ST.insert_reps`](formal/ST/Price.lean), [`ST.small_price` and `prices_to_lp`](formal/ST/LP.lean) and [`KSum.extend_columns`](formal/KSum/Truncation.lean) cover the zero-price representatives, threshold sum and extension to unrestricted columns. |
| Lemma 4 and Lemmas 7–8, pp. 5, 8–13 | [`ST.bills`](formal/ST/Expenses.lean), [`ST.Local.batch_tax`](formal/ST/Tax.lean), [`ST.transaction`](formal/ST/Savings.lean) and [`ST.Program.execute`](formal/ST/Concert.lean) handle local payment and joint changes. Follow [`ST.Rack.all_steps`](formal/ST/SwapAll.lean) through [the radius bound](formal/ST/Radius.lean) and [`ST.Rack.Index.drop` and `close`](formal/ST/Closed.lean) for the actual projected neighborhood. |
| Lemma 9, pp. 14–17 | [Rational offers](formal/ST/Rows.lean), [`ST.Kernel.table_checked`](formal/ST/Checked.lean), [soundness](formal/ST/Sound.lean), [translation](formal/ST/Translate.lean) and [`ST.Local.Gain.any_height`](formal/ST/Window.lean) give the finite implication and extension to all depths. |
| Lemma 3 and the use of Lemma 10, pp. 5, 17–20 | [`ST.Branch.joint`](formal/ST/Joint.lean) and [`initial`](formal/ST/Initial.lean) attain the needed conditional average. [Site installation](formal/ST/Activate.lean), [`seed`](formal/ST/Seed.lean), [`ST.Local.at_depth`](formal/ST/Tail.lean) and [`ST.Problem.cover`](formal/ST/Compare.lean) yield one admissible purchase. Equation (24) for every realization is the manuscript's proof route. The formal proof establishes the sufficient existence bound. |
| Section 9, pp. 21–22 | [`ST.Sparse.fast`](formal/ST/SparseTime.lean), [`ST.Time.Known.solve`](formal/ST/SearchTime.lean) and [`ST.Bare.machine`](formal/ST/Addendum/Binary.lean) account for the search and bit I/O. See [four-tape semantics](formal/Steiner/Turing.lean), [absolute positions](formal/ST/Absolute.lean) and [`ST.Ran`](formal/ST/Driver.lean). |

The proof covers the named mathematical claims and the specified algorithm, up to the stated choices of ordering. It does not certify the PDF as text, the figures, every explanatory identity, an arbitrary software implementation, malformed encodings or practical resource use. The machine requires no supplied witness, pricing table, LP vector or precision parameter.

## Finite computation

Run `python3 -BI check_certificate.py` in this directory with Python 3.10 or later. This second implementation reads a fixed data format within the Lean sources. It does not run Lean or a solver. It builds the matrix from harmonic loads and the tax formula, checks the packed [bank](formal/ST/Bank.lean) and traverses the [root](formal/ST/Checked.lean) and all 66 [case files](formal/ST/Verified). See Sections 7.3–7.5 for why the five branches cover every nonnegative window, including ties, and how the finite bound extends to arbitrary heights.

| Quantity | Checked result |
| --- | --- |
| Rows × coordinates | 800 × 48 |
| Internal nodes and leaf occurrences | 20,214 and 80,857 |
| Distinct leaf codes | 69,254 |
| Maximum branch depth and pairs per leaf | 18 and 18 |
| Signed coordinate comparisons | 3,881,136 passed |
| Minimum integer slack in (23) | 49,759,744,921,286,400 |
| Exact limiting credit in (27) | 408312323/312000000000 |
| Invalid controls | Wrong weight sum, unavailable row, and legal zero row with insufficient dominance all rejected |

Expected last line is `PASS (finite certificate and constants)`. All arithmetic is exact, with no random seed. The v1 macOS arm64 runs took 9.27 seconds with CPython 3.14.4 and 7.82 seconds with CPython 3.12.16, with maximum resident sizes of about 67 and 62 MiB respectively. Wall time varies with load. Two non-author AI readers separately derived the matrix and checked the entire tree with signed arithmetic. They obtained the same minimum slack. In separate copies, changing a packed row, using a split outside the action range, changing a stored permission mask and replacing a leaf by a correctly weighted zero row each caused rejection. The standalone script tests the distributed data and the numerical consequences of the tail formula. Proof of the general reduction and of the tail identity is a separate obligation addressed in the paper and formalization.


## Lean build and axioms

Use [Lean 4.35.0](formal/lean-toolchain) with the corresponding Lake and [Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`](formal/lakefile.toml). Keep all nine resolved Git revisions in [`lake-manifest.json`](formal/lake-manifest.json). The revisions are in the `rev` fields. A first build needs access to those dependencies or local copies of them. Their code is external. Do not update the lock to reproduce this version.

In a new copy of the entry, with no prior project build and no preset `LEAN_PATH`, run

```sh
cd formal
export LEAN_NUM_THREADS=1
lake --no-cache --wfail build ProofBundle
probe=$(mktemp -d)
cat > "$probe/Inspect.lean" <<'LEAN'
import ProofBundle
#check ST.Bare.with_full_columns
#check ST.Full.equal
#print ST.Bare.Execution
#print ST.Bare.Compared
#print ST.Full.SameLP
#print axioms ST.Bare.with_full_columns
#print axioms ST.Full.equal
#print axioms steinerTree1385
#print axioms ST.Kernel.table_checked
LEAN
lake env lean "$probe/Inspect.lean"
```

The build must finish successfully. The two displayed declarations and the shorter graph theorem each depend transitively on `propext`, `Classical.choice` and `Quot.sound`. The isolated arithmetic statement `ST.Kernel.table_checked` uses only `propext`. The proof checks certificate decisions by kernel reduction. The Python checker is outside the formal dependency chain.

### Version 1 checks on this source and lock

On 14 December 2026, a source AI and a separate AI reviewer started from zero project objects in two isolated, network-disabled directories on one macOS 15.7.4 arm64 machine. They used the same SDK and separate copies of cached third-party dependencies at the locked revisions. The first two runs mapped Lake package paths to those copies. Both rebuilt all 232 modules, with matching project `.olean`, `.ilean` and generated C bytes. The reviewer checked the source identities against the submission and audited the imported dependency files. Neither run rebuilt the SDK or all upstream libraries from source.

A third clean build by the source AI used the ordinary directory layout and the command above, with the nine local Git checkouts and their caches under Lake’s package directory. There were no package path overrides and no preset Lean search path. The build and separate import and axiom probe passed. The 232 project object files matched the first two runs byte for byte.

The builds took approximately 17, 18 and 29 minutes with one Lean thread under varying system load. The third build used about 490 MiB for the project and 2.3 GiB for the staged packages, in addition to the SDK. A new installation can require substantially more space and time. These observations concern proof checking. The graph algorithm was not benchmarked.

### Proof terms and trust

The source AI compared the proof with separate restatements of the graph and tape contracts, including the two LP definitions, by type-checking the statements and the needed equivalences. These review statements are outside the distribution. For 138 selected declarations from the distributed project and 23 review declarations, Lean’s axiom reports and a direct traversal of an export agreed. A non-author AI separately traced transitive dependencies from the export, including the path from the main statement to the actual multiple-record exchange, the all-height bound and the time bound. The combined type and value closure of the main statement reached 42,532 named declarations, including all 3,669 case theorems and 917 assembly theorems.

The union of those axiom sets was the three standard axioms above. No admitted proof or additional native-computation axiom was found. These checks rely on the declared formal statements, Lean’s foundational rules, the toolchain and the machine used for checking. They cannot establish that the chosen definitions express the intended problem. That was reviewed separately.

### Supplemental local replay in version 1

A fresh lean4export 3.1.0 export from the first clean build and the review statements contained 43,400 named declarations, including constructors and recursors. Its SHA-256 was `d0de4b1af49d17d3703b88bb4c726f391063abe7037ca56e186069315f3f1b4e`. Each run below read that same export. Elapsed times exclude the build and time spent in the queue.

| Local program | Result on 14 December 2026 |
| --- | --- |
| Nanoda | Exit 0 in 1,476.06 seconds. Only the three listed axioms allowed. |
| leanchecker | Exit 0 in 693.22 seconds. Lean default kernel. |
| leanchecker-paranoid | Exit 0 in 647.79 seconds. Lean default kernel. |
| lean4lean | Exit 0 in 765.58 seconds. 41,471 declarations reported. |

The count reported by lean4lean uses a different convention. The export has 41,474 top-level records, with each inductive bundle counted once and four quotient records counted separately. Grouping the four quotient records gives 41,471. All runs share an exporter, and both leanchecker programs report the default Lean kernel. The extra replay uses local review material and tools outside this distribution. The reproducible checks using the distributed files are the Lean build, the inspection commands above and the finite checker.

### Mathematical and editorial review of version 1

The source AI checked definitions, quantifiers, both directions of the LP conversion, price recovery under simultaneous edits, the joint choice of orientations, the reduction to the finite tree, and the bit cost through output. A non-author AI reader reconstructed the paper proof before inspecting the Lean sources. An initial draft was corrected to fix the position of each leaf at its terminal, permit concatenated walks, use $1/h-1/(h+1)$ on the left arm in Section 7.5, and distinguish the two entries of the other child in the star. The reader rechecked these changes. The formal coefficient and the numerical bound already used the correct load. A second non-author AI reader checked the final statements, the core proofs and their correspondence to the formal sources. Neither reader reported an outstanding mathematical defect. Their readings and independent arithmetic checks are separate from the machine builds.

The [v1 typesetting commands](https://github.com/LamKappa/research-results/blob/86493b8f66c23894fd6d36a52114b121601a4ba9/results/steiner-tree/approximation/README.md#reproduction) used pdfTeX 1.40.29 in TeX Live 2026. Two empty-directory, three-pass compilations gave identical PDF bytes. The final log had no unresolved references, missing characters or box warnings. All 24 pages were rendered and inspected, including the three link diagrams, the sign and coefficient tables, page breaks and bibliography. Internal destinations, embedded fonts, metadata and external link targets were checked separately. The full proof data are supplied with the article and are needed to reproduce Section 7.4.

### Version 2 typesetting

The [current instructions](README.md#reproduction) use pdfLaTeX with TeX Live 2026. Two clean three-pass builds produced identical bytes. All 25 pages were rendered and inspected. We checked the fixed title, page numbers, new links, equation and theorem labels, bibliography, mathematical text, embedded fonts and PDF properties against the source and the v1 release. The mathematical text in the TeX source was compared byte for byte, with the new comparison kept outside the proof.
