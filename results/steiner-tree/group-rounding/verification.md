# Verification of A 23/18-Approximation for Steiner Tree

**AI research candidate · steiner-tree/group-rounding/v2 · 1 January 2027**

For positive optimum, the returned tree costs strictly less than 23/18 times the minimum cost of a connecting tree. Zero cost and infeasibility have separate guarantees. No human proof review is claimed.

[Paper, version 2 (41 pages)](paper.pdf) · [TeX](paper.tex) · [Previous edition](https://github.com/LamKappa/research-results/blob/a6373f05e7157d174de667cb852da9c7be913a31/results/steiner-tree/group-rounding/README.md)

This revision changes the exposition only. The statements and arguments were compared with the preceding manuscript. The Lean sources, dependencies and computational evidence are unchanged. No new Lean build is claimed.

| Current file | SHA-256 |
| --- | --- |
| `paper.tex` | `239d22ef6ad3ec1849061cfccde7c54b9d625014e234c3e4697d93636395aa37` |
| `paper.pdf` | `cbf8ba6b189e4f52ac493daa7452475615d5b745942e244400437f37a084b1de` |

## Statement numbers in this edition

| Original | Current statement | Proof in the revised PDF | Lean |
| --- | --- | --- | --- |
| 1 | [1.1, graph algorithm](paper.tex#L139) | [pp. 4–11](paper.pdf#page=4) and the last step on [p. 39](paper.pdf#page=39) | [DD.steinerTree2318](formal/DD/Finish.lean#L49) |
| 2 | [2.1, one group](paper.tex#L290) | [p. 6](paper.pdf#page=6) and [pp. 11–39](paper.pdf#page=11) | [DD.optimal_charge](formal/DD/Minimum.lean#L28) |
| 3 | [2.2, group vector](paper.tex#L306) | [pp. 6–7](paper.pdf#page=6) | [DD.group_vector](formal/DD/Core.lean#L22) |
| 4 | [5.1, outside label](paper.tex#L700) | [pp. 11–13](paper.pdf#page=11) and [p. 39](paper.pdf#page=39) | [DD.Outside.outside_charge](formal/Exterior.lean#L447) |

The [entry table](paper.pdf#page=40) separates the program on graph inputs from statements about real vectors. The clock constraints, loss inequality and residual test now appear as [(2.1)](paper.tex#L261), [(13.4)](paper.tex#L2498) and [(14.1)](paper.tex#L2639). The [certificate for real lengths](paper.pdf#page=35) uses the original data.

## Earlier verification record

The checks, dates, hashes and manuscript locations below refer to [the preceding edition](https://github.com/LamKappa/research-results/blob/a6373f05e7157d174de667cb852da9c7be913a31/results/steiner-tree/group-rounding/verification.md) or the earlier versions identified there. The new text retains the same mathematical claims.

**steiner-tree/group-rounding · v1 · AI research candidate · 31 December 2026**

The [paper](https://github.com/LamKappa/research-results/blob/a6373f05e7157d174de667cb852da9c7be913a31/results/steiner-tree/group-rounding/paper.pdf) treats ordinary Steiner Tree on finite undirected graphs with nonnegative rational edge costs. The algorithm is deterministic and polynomial in input bits. The strict factor for positive optimum compares with an actual edge set. No human proof review is claimed.

## Statement map

| Paper | Lean entry and interpretation |
| --- | --- |
| 1, pp. 1–7 | [DD.steinerTree2318](formal/DD/Finish.lean#L49) proves [DD.Goal](formal/DD/Target.lean#L59). [DD.specified_machine](formal/Candidate.lean#L13) fixes one program and one exponent before all valid inputs. For input length $L$ the step bound is $(L+2)^d$. The [time and cost proof](formal/DD/Finish.lean#L37) uses the same output bits. |
| 2, pp. 3, 7–34 | [DD.optimal_charge](formal/DD/Minimum.lean#L28) compares the integrated minimum cost with **any** support connecting the group to the root. The internal labels have singleton rate one and meet every subset condition of (1). [DD.treeComparison](formal/DD/Window.lean#L8) supplies the tree estimate. |
| 3, pp. 3–4 | [DD.group_vector](formal/DD/Core.lean#L22) and [DD.fixed_vector](formal/DD/FixedVector.lean#L13) cover a feasible real group vector with connecting supports, including least-cost columns. Given exact purchases the latter fixes the selection and pruning rule. Its number of purchases is at most the number of nonroot terminals. |
| 4, pp. 8–9, 34 | [DD.Outside.outside_charge](formal/Exterior.lean#L447) minimizes over actual edges and an outlet choice. A further label of unit singleton rate may share clocks arbitrarily. If marked it incurs one fee $b$ on using the outlet, with $0\le 10b\le 3t$ for nearest distance $t$. [DD.Outside.empty_branch](formal/Exterior.lean#L474) covers empty demand. |

The [output specification](formal/DD/Target.lean#L44) gives exact rejection of infeasible instances and otherwise a list of distinct original IDs. [DD.Quality](formal/DD/Physical.lean#L55) includes connectivity, acyclicity, the zero and positive optimum cases and the conventions for zero or one terminal. The graph may contain loops and parallel edges. Input fractions can be unreduced. The guarantee concerns valid encodings. No behavior is specified for malformed bit strings.

The coefficient in 2–4 is $\beta=23/18-10^{-11}$. The minimum in 2 can be a forest with different exits. [Integrated](formal/DD/Minimum.lean#L10) uses an antiderivative and a right limit at zero. The proof works with finite laws at each time, allowing shared clocks. Deterministic choice with real vectors is a mathematical statement. For 1 the program constructs its own rational rates by [weak minimization and exact repair](formal/DD/LLP/Solver.lean#L43), [restores original paths](formal/DD/Scale/Restore.lean#L14) and [compares offsets](formal/DD/Scale/Algorithm.lean#L45). Its bound is $(\beta+10^{-12})(1+4/10^{13})<23/18$. The group limit involves $2^{10^{13}}$. No practical solver or 23/18 guarantee for either the hypergraphic partition LP or the bidirected cut LP is claimed.

## What the finite test covers

[Section 14](https://github.com/LamKappa/research-results/blob/a6373f05e7157d174de667cb852da9c7be913a31/results/steiner-tree/group-rounding/paper.pdf#page=30) describes the real inequalities. The [price table](certificates/prices.json) contains the 58 state rows, six slopes and six hinge coefficients. These integers are also in [Data.lean](formal/DD/Tile/Data.lean). Run `python3 -BI check_certificate.py` from this directory with Python 3.11 or later. No optimizer or network is used.

- The [checker](check_certificate.py) reconstructs the rows with unpacked exact arithmetic. It checks the order, enabled rows and coefficient signs in (55), including one deliberate change to a multiplier that must fail. The observed counts were 176 batch files, 574 sublists, 2,300 tasks, 77,739 splits, 86,318 active leaves and 2,014,100 nonzero multipliers. The ordered job list has SHA-256 `dc299e296bbd496396f4548e18b8f8e802562e9ea2303a98c32e64e41d8fd57f`.
- The Lean proof separately [decodes packed comparisons](formal/DD/Tile/Stream.lean#L138), [covers the task list](formal/DD/Fan/End.lean#L185) and [returns to real lengths](formal/DD/Nominal.lean#L7). The [long-stem allowance](formal/DD/Constants.lean#L67) covers all three simultaneous losses in (53). The [ten-position argument](formal/DD/Block/Ten.lean#L13) and [induction](formal/DD/Block/Settle.lean#L49) handle arbitrary depths.
- The Python test checks the data and the finite part only. It reads the same witnesses. The theorem does not trust Python, an optimization run, a sample of lengths or a height cutoff. See the [source guide](formal/README.md#follow-a-certificate) for one batch and its role.

## Rebuilds and limits

Use the [build instructions](formal/README.md#build). Both the default target and the separate `Exterior.lean` command are required to check all four statements. The versions used were Lean 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), Lake 5.0.0-src+eb6cafb and [nine locked dependencies](formal/lake-manifest.json), including Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

1. On 30 December 2026 UTC, the source team and a separate AI reviewer who did not implement the proofs each rebuilt all 559 main project modules from source in a fresh directory. They used different batch schedules and finished with the default build. The rebuilt project `.olean` files matched byte for byte. The reviewer checked 76 named targets and the transitive axioms of 17,175 project declarations. The [default entry](formal/Candidate.lean) itself prints 21 axiom checks.
2. The separate reviewer compiled the outside-label extension against that rebuilt base. Its imports use 474 main project modules. Checks covered 47 declarations in the extension, including four named results and ten additional probes. This extends the admissible outside label beyond the internal labels used in the main induction. The main algorithm is independent of this extension.
3. Both checks were on the same macOS arm64 host, with pinned third-party caches. Neither rebuilt Lean or all of Mathlib from scratch. Only subsets of `propext`, `Classical.choice` and `Quot.sound` appeared in the project axiom checks. The combined input digest below joins the two verified sets. No third cold build of a new combined target is claimed.
4. The source team also checked exported proof terms with Nanoda. One export from the 21 main roots included 39,767 declarations. An overlapping 19-root export included 39,899, covering the main entry, the four outside results and auxiliary diagnostics, some outside this distribution. Both used the same three permitted axioms. These checks share the Lean export step. Large exports and diagnostic wrappers are omitted and are unnecessary for the Lean rebuild.
5. The paper was separately read against the proof inputs by additional AI readers. The manuscript presents some equivalent arguments differently. For example, the exposure bound uses a walk in Section 4 and [nearest representatives](formal/DD/Scale/Offsets.lean#L63) in the formal proof. The two routes use the same comparison cost. The [provenance notice](NOTICE.txt) identifies the reused libraries. No earlier approximation factor is a hypothesis. AI reviews can share errors. These checks do not certify prose, provenance, historical priority or arbitrary software environments.

The proof inputs total 127,495,384 bytes, including 125,005,392 bytes in the batches. On the checking host the main rebuilds took about 88 and 79 minutes of active elapsed time respectively, excluding shared-machine waits. The extra compilation took about 11 seconds. On 31 December 2026 UTC a separate run of the unpacked checker with Python 3.14.4 on macOS 15.7.4 arm64 took about 9 seconds. It is deterministic and uses no seed. These are observations for verification, unrelated to the graph algorithm's running time.

## Version fingerprints

The [TeX](https://github.com/LamKappa/research-results/blob/a6373f05e7157d174de667cb852da9c7be913a31/results/steiner-tree/group-rounding/paper.tex) was compiled three times with shell escape disabled and rebuilt separately in a clean directory with identical PDF bytes. All 36 pages were rendered and inspected. The [build and citation notes](README.md#building-and-citing-the-paper) give the paper commands. For the recorded local builds the time zone was UTC and `SOURCE_DATE_EPOCH=1798675200`. Different TeX distributions need not produce identical bytes.

| SHA-256 input | Digest |
| --- | --- |
| `paper.tex` | `9a90c40319f1fba4b18ea1cf42b809ad8dd65d15ebdbb73feea4c5759d9d2e01` |
| `paper.pdf` | `9d5e857ceaa35d93cc2a51d19cbf61707fa316096bf402ce2a0173968a0b0af1` |
| `certificates/prices.json` | `9f32764c62d85e1c0f4854f16cb00b30d17dd96c34678651fb97736b73fb451d` |
| `check_certificate.py` | `4606c957c126ac420b8c7e2b8d4b8d67c41eec5e6fc4b218b943136287a0a0ee` |
| Main project, 559 sources and 3 configuration files | `3f947d33a34a092ee1c560c50139b5154adc29597e5e5f34e070c0490ffbe8db` |
| `formal/Exterior.lean` | `7128223e78e287446a4d5f3ae9ef9685904494a52e4873794ff8b1b1dd374188` |
| All 560 sources and 3 configuration files | `2c37130ddeaede8872945dbe8d7c6d64520f57893d3bf59614d887daa444a16d` |
| Same combined set, relative-path line format | `c1266d0189c69170aa3e67d0775c9647e19212fcedf4c9b8e0b59fca24d6f84d` |

For a project digest use tracked `.lean` files, `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. For the main digest exclude `Exterior.lean`. Map each path including `formal/` to its lowercase SHA-256. Hash the UTF-8 bytes of `json.dumps(mapping, sort_keys=True, ensure_ascii=False, indent=2) + "\n"`. The line format instead hashes the sorted list of paths relative to `formal/`, each written as its digest, two spaces, the relative path and a line feed. Documentation and `order.txt` are outside both formats.

The large-operator and delimiter mappings for PDF text extraction adapt the [typesetting source of *A 2.087-Approximation for Closed Offline TSP with Release Times and Service Durations*](https://github.com/LamKappa/research-results/blob/offline-rtsp/three-windows/v1/results/offline-rtsp/three-windows/paper.tex#L37-L70), maintained by Chang Xu (LamKappa), under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The mappings match this paper’s font subset. Tall braces use Unicode pieces.
