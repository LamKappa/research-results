# Verification of A Randomized 2.13-Competitive Algorithm for Closed Online TSP with Known Locations

**AI research candidate · online-rtsp/known-locations-expected/v2 · 1 January 2027**

The competitive guarantee is in expectation. Lean formalization is incomplete. The evidence consists of the written proof and the exact certificates. No human proof review is claimed.

[Paper, version 2 (52 pages)](paper.pdf) · [TeX](paper.tex) · [Previous edition](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/README.md)

This revision changes the exposition only. The statements and arguments were compared with the preceding manuscript. The certificate inputs, checkers and scope of the written review are unchanged.

| Current file | SHA-256 |
| --- | --- |
| `paper.tex` | `46c82ff28b9e45810fa543adec2a1159b7c0aa2cb9421e8339426191cd47ec94` |
| `paper.pdf` | `01b1bf111646c5751a6b49e35e20975c03823ce484633bba37124a1c9abb3b89` |

The revised statement is [T1, Theorem 1.1](paper.tex#L276). The original Lemmas 1–8 correspond to 2.1, 2.2, 3.1, 4.1, 5.1, 6.1, 8.1 and 9.1. See [the distribution](paper.tex#L1022), [the shared tape](paper.tex#L2439), [the proof of the expected cost bound](paper.tex#L2745) and [the online policy](paper.tex#L2973). [Appendix C](paper.tex#L3562) and the original computational certificates retain their scope. The input checklist includes the revised document hashes.

## Earlier verification record

The checks, dates, hashes and manuscript locations below refer to [the preceding edition](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/verification.md) or the earlier versions identified there. The new text retains the same mathematical claims.

**A Randomized 2.13-Competitive Algorithm for Closed Online TSP with Known Locations**  
**AI research candidate · 23 December 2026 · Lean formalization is incomplete.** This edition relies on the written proof and reproducible exact certificates. No human proof review is claimed. The manuscript has not been peer reviewed.

This is closed Online Release-Time TSP (RTSP) with known locations, release times revealed online and known nonpreemptive service times including zero. All labels and rational symmetric distances are known at the start. The guarantee is randomized and in expectation on every fixed calendar. Locations revealed only upon release and adaptive changes to the calendar are outside the result.

[PDF](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.pdf) · [LaTeX](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.tex) · [Exact model](model.md) · [Reproduction and formats](certificate-guide.md) · [AI roles](AI.md)

## The single claim

[T1, page 1](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.tex#L255) states that one algorithm works for all finite instances. For each instance and calendar fixed independently of the tape, the expectation of its completion time over at most 256 private independent fair bits is at most $213/100$ times the actual offline optimum. There is no additive error. Service eligibility, nonpreemption, return to the depot and a polynomial upper bound in the total encoded bit length hold **on every tape**. The theorem gives no such cost ratio for a specified tape. The eight lemmas and the three appendices are supporting arguments. No separate theorem is claimed on the basis of an individual table.

| Obligation | Written argument | What has to be checked |
|---|---|---|
| Original instance and comparator | [Section 1](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.tex#L233) and [Lemma 1](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.tex#L361), pp. 1–3 | The order argument allows arbitrary offline waiting. Projection at each service leaf preserves eligibility and the final clock, including positive service at the depot. |
| Static baseline and grouping | [Section 2](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.tex#L357), [Lemma 2](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.tex#L560), [Appendix A](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.tex#L2977), pp. 3–6 and 37–41 | The ordinary 3/2 construction is used on group sites. Near-optimal routing is required only on the hereditary skeleton domain. The two uses of the contact trees are charged. |
| One physically consistent prefix | [Section 3](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.tex#L588), [Lemma 3](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.tex#L756), [Lemma 4](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.tex#L930), pp. 6–10 | Distinct return candidates have the same prefix. The last wait and return forest use actual locations and the fixed optimum. |
| Implementable choices | [Section 5](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.tex#L957), [Lemma 5](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.tex#L1041), [Lemma 6](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.tex#L1161), pp. 10–15 | For each representative, reference windows map to physical appointments. An observation cutoff never requires future information. Packet and arc choices use current data. |
| Forest and missed services | [Section 7](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.tex#L1346), [Lemma 7](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.tex#L1642), [Appendix B](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.tex#L3296), pp. 15–21 and 41–42 | The auxiliary out-tree is chosen before opening a piece. Membership of a leg in the suffix uses its departure threshold. The encounter test applies to a whole comparison order. |
| Delay and the restart | [Lemma 8](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.tex#L1892), [Section 10](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.tex#L2047), pp. 21–28 | A wide batch has a fixed eligible list. The list is recut and reconnection charged. All previously traveled branches remain in the account. The next sweep uses the measured bill of that history. |
| Tape and expectation | [Section 11](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.tex#L2321), pp. 28–32 | The bit split is 1, 55, 130 and 70. Row extension is causal. Pair tests pay for first-pass positive errors. The last-pass mean excludes lateness caused by other groups from its conditioning. |
| Numerical implication | [Section 12](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.tex#L2609), [Appendix C](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.tex#L3403), pp. 32–35 and 42–47 | Charge each optimal instant once. Bound the joint excess on the same representative. Verify both inequalities (66) and the error terms before (67). |
| Same policy and worst-case resources | [Section 13](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.tex#L2828), pp. 35–37 | All decisions, alternative row computations, input and output belong to one algorithm. The bit bound counts the dates retrospectively. The physical clock is separate. |

## Computational coverage

The exact verification has distinct layers. The following files make their dependencies explicit.

- [Input index](certificates/index.tsv) and [file manifest](evidence/inputs.txt). The index fixes the first applicable profile including the last interval's continuation to 3. The proof maps actual lengths, phases and cutoffs to this finite domain.
- [Grid record](evidence/grid.json). An additional AI reader implemented a second accumulation using inverse bin boundaries and second differences. The 54 seven-line outputs matched byte for byte, including all 360,000 endpoint prices. In particular all 359,892 positive-time entries were compared. The 3,176,163,200 representative/bin combinations are accounted for through ranges of affine values. Counts of the implied ticket/bin combinations do not mean that a loop evaluated them individually.
- [Local record](evidence/local.json). The grid programs share [prices.hpp](certificates/prices.hpp). Independent scalar recomputation and direct chord tests check that shared dependency separately. The per-table sets of 5,582,806 action-index/quota keys agree. Deduplication by parameters, quota and mesh gives 958,573 curves and 83,273,868 chords. The second check used the quadratic inequality (73) over 1,218,445,152 reading subintervals, 71,426,800 with interior minima to test.
- [Exact intervals and error bounds](evidence/intervals.json). For each band the income difference is a convex quadratic. Its minimum can occur between endpoints, as in C2. The pressure comparison is affine after multiplication by the true period. The smallest income margin is $2402375921/4000000000000$ in A0. The smallest normalized pressure slack is $34885140643/1292714000000$ in T02. The final coefficient in (67) is strictly smaller than $213/100$.
- [Negative tests](certificates/test_damage.py). The public suite rejects 26 changes to data or summaries. A separate grid test changed two positive-time entries while preserving the sum and initial price. The complete reconstruction rejected it. It is among 14 recorded negative cases for that implementation.

## What review changed

The source review adopted the cyclic tree-prefix algorithm and the service-list bill (42), with the physical split in (41). The nonauthor reviews required explicit treatment of paid root copies, whole legs across an observation threshold and the scope of the five-index estimate. The estimate applies to each nonempty action. The T50 example shows why the residual probability can accumulate more rounding error. The proof compares costs to the empty action throughout.

Two preliminary auxiliary arithmetic checks evaluated a decreasing exponential at the wrong argument endpoint for an ordinary-ticket income bound. The primary generator used the correct direction. An independent integer comparison covered all 172,032 ordinary parameter pairs, including cases outside the active subset. Correcting the direction left the final price ticks unchanged. The revised auxiliary code was rerun. An early range-count discrepancy at the closed end of a window in the second aggregator was resolved before its complete run. The certificate includes the conservative convention at a terminal work coordinate. See [Section 11.1](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.tex#L2331) and [Appendix C.5](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.tex#L3581).

## Runs and review

[Machine-readable run summary](evidence/checks.json) · [Reproduction guide](certificate-guide.md) · [Research path](research/route.md)

All measurements below were made on 23 December 2026, UTC, on a macOS 15.7.4 arm64 host using CPython 3.14.4 and Apple clang 17.0.0. These are elapsed times. Some checks overlapped. Do not add them to estimate the time of a single reader run.

| Check | Who and outcome | Boundary |
|---|---|---|
| Proof and implementation | The source team checked T1 from the original model through the final comparison, including service and all tape and time quantifiers. Separate AI readers checked the paper and its revisions. | They saw the claim and relevant proofs. This was not a blind or human review. |
| Primary price reconstruction | The original C++ source was run on all 54 profiles with signed-overflow, shift and integer division diagnostics. All seven-line results matched. Two workers took 1 h 45 min 29 s. | Full reconstruction of the candidate columns. |
| Second implementation | A nonauthor AI reader wrote and ran the alternate aggregation for all 54 tables in 0 h 33 min 4 s. A different reader checked that implementation. | The first grid pass and the second share the local price library. The largest measured resident set for a single grid worker was 324,501,504 bytes. |
| Local bounds | A separate numerical pass checked the scalar values, directed endpoint formulas and all used meshes with undefined-behavior diagnostics in 0 h 15 min 59 s. | The geometry allowance in the Python budget was aligned with Lemma 2 afterward. The output of the exact interval check was byte-identical on both versions. |
| Clean integrated replay | An additional AI reader who wrote neither the article nor the two aggregators copied the 118 checked files into an isolated directory. The final full command with two workers took 1 h 54 min 14 s. It returned success, then the damage suite rejected 26 changes. | The inputs before and after the run matched. This replay used the same host and compiler family. Peak memory for the entire run was not measured. |
| Examples and figures | A reader independently simulated the example service clocks. The source team reviewed 48 rendered pages and rebuilt the PDF from the sole LaTeX input with identical bytes. | The example uses a fixed route. It checks no universal ratio. |

The proof-checking arithmetic is deterministic and takes no random seed. To repeat the integrated and rejection checks, run from the directory of this page with a writable temporary directory.

```sh
CXX=clang++ python3 -IB certificates/replay.py full --jobs 2
python3 -IB certificates/test_damage.py
```

For a smaller environment test, `python3 -IB certificates/replay.py example` recomputed both grids of T49 in 0 h 3 min 28 s, including compilation and the global saved-column checks. It does not regenerate the other 53 profiles.

## Exact identity

| Object | SHA-256 |
|---|---|
| [PDF](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.pdf), 48 pages | `fe9b75d0433cce87a2de6c97706ed6a3bce8b7ce2ec0b61d89573c367a1d2f69` |
| [TeX](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.tex) | `d12236d396368dadb3d8528625fa4b1ce4e894566f62c71ed33cea8f40281e59` |
| 118 distributed files in `certificates/`, with the path prefix | `2bf767839d9b9c9903781670893f21344e83a1dea84eda8b71f3b8cf35ac2d29` |
| [Profile index](certificates/index.tsv) | `ae4615ba15b06210ac7ba6002fc194ed69b9e418a462dfb3f6f6cdafa9708eaa` |
| [Continuous interval report](evidence/intervals.json) | `a1cf28cd8771625d615936774f6d7b1ae34ba1b4dd7502df9becc8b57d99abba` |
| [Run summary](evidence/checks.json) | `254d9ce0370cd5a789ddb84686c615734d13e01d4c0565290f7f1e525031fc89` |

For the kit identity, sort the POSIX paths relative to this page using byte order. Hash the concatenation of each lowercase file SHA-256, two spaces, its path and a newline. Use only the 118 paths beginning with `certificates/`. The [manifest](evidence/inputs.txt) covers the other materials too, excluding itself. It can be checked independently of the computational driver.

## Evidence limits

A written argument connects the finite checks to all rational inputs. The checking programs have no access to actual future dates and play no part in online dispatch. Their successful replay does not independently establish that the mathematical model, reduction, implementation or derivations are correct. The computational trust base includes the supplied code and data, directed enclosures, integer libraries, compiler and host. Independent AI reviews may share blind spots. The measured times concern verification of the price certificate. They are not running times for the theoretical dispatch algorithm.

No complete Lean proof is supplied for T1. This entry contains no partial formal project. A separate deterministic result, cited for technical context, does not establish this expected guarantee. There is no claim of practical deployment, priority or an optimum competitive factor.
