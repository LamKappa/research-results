# Reproducing the price certificate

[Paper](paper.pdf) · [Model](model.md) · [Verification scope](verification.md) · [Claim and citation](README.md)

This guide covers the finite calculations for T1 of `online-rtsp/known-locations-expected/v1`. The paper proves why the calculations suffice for continuous inputs. **Lean formalization is incomplete.** These programs verify the cost inequalities. They do not dispatch the vehicle through the enormous enumeration in Section 11.

## From a clean copy

Work in the directory containing `paper.tex` and `certificates/`. Use an ordinary local filesystem, Python 3.11 or newer with its standard library and assertions enabled. For the long modes use a local C++17 compiler with signed and unsigned 128-bit integers and `__builtin_clzll`. Set `CXX` to the compiler executable if needed. The tested host used CPython 3.14.4 and Apple clang 17.0.0 on macOS arm64. No packages, network connection, solver or training data are required. Keep the distributed text files unchanged, including LF endings.

Check the [input manifest](evidence/inputs.txt) against the copy you intend to reproduce. On macOS use the first command below. On Linux with GNU coreutils, `sha256sum -c evidence/inputs.txt` is equivalent.

```sh
shasum -a 256 -c evidence/inputs.txt
python3 -IB certificates/replay.py quick
python3 -IB certificates/test_damage.py
python3 -IB examples.py
```

The quick calculation checks the saved columns, the continuous intervals and the final error budget. It checks the index and input hashes, action eligibility, knot order, weights, width restrictions, representative ranges and the consistency of the band payments and endpoint sums. Its success assumes the saved internal price columns. A hash alone cannot establish that they are valid. The damage suite rejects 26 mutations. [Examples](examples.py) reproduces the A0 reservation split, the T50 rounding example and the restart arithmetic. It also checks 361 small fixed calendars for a shadow route with a transit and two services. These examples are separate from T1's full-domain proof.

For a complete run, use

```sh
python3 -IB certificates/replay.py full --jobs 2
```

The driver first checks the data, compiles in a fresh temporary directory, runs the scalar reconstruction and local curve audit, and compares both grid calculations with each supplied output. It also compares the full per-table sets of curve keys and rereads input and source identities. A successful run ends with `PASS full`, followed by elapsed time. A nonzero exit or interrupted run is incomplete. The default is one worker. The optional `--jobs` value from 1 to 8 caps concurrent table tasks. The scalar and local curve passes are serial. `--sanitize` also requests the compiler's undefined-behavior sanitizer and disables recovery after a diagnostic. It may slow a run substantially.

Allow several hours, a writable temporary directory and additional space for compiler output. Two workers and 2 GiB of working memory beyond the operating system are a planning allowance. The tested kit has 118 files occupying 12,252,370 bytes. It contains no compiled objects. The [measurement record](evidence/checks.json) distinguishes wall time from CPU and states which memory observations were made.

## What each mode covers

| Mode | Work beyond the quick input and budget checks |
|---|---|
| `example` | Both grid implementations on just [T49](certificates/profiles/T49.txt). Other profiles keep their saved prices. |
| `local` | Recompute the scalar totals and the initial-bin check, enumerate the used curves and check the whole local envelope. |
| `primary` | Regenerate all seven lines of every output with the original aggregation. |
| `audit` | Run the scalar and curve checks, then use the second aggregation on every table and compare the curve key sets. |
| `full` | Combine `primary` and `audit` on the same frozen data. |

For example, the following commands exercise one table and print the complete exact interval report. The JSON command concerns the saved columns.

```sh
python3 -IB certificates/replay.py example
python3 -IB certificates/budget.py
```

The expected SHA-256 of the [T49 output](certificates/outputs/T49.txt) is `ab88172685b7fce79febd76861ad47ea003e2470bf1ea8ef066959025177831b`. The second command's stdout matches [intervals.json](evidence/intervals.json). Its rational values are strings so long numerators and denominators survive JSON round trips without conversion to binary floating point.

## Where to inspect the mathematics

1. [Section 5](paper.tex#L1022) maps every group length and phase to a ticket distribution. [index.tsv](certificates/index.tsv) is in selection order. At a shared endpoint choose the first containing profile. C2 uses its left comparison prices from 0.48 through 3, with the actual period still changing.
2. Each input begins with format number 16401, the eleven fields in Section 5.1, and counts of actions, bands and knots. Actions have four integer fields. A knot gives a length in units of $10^{-8}$, followed by 50 sparse rows of index and count pairs. Interpolate with integer numerators and floor after combining the two sides. Only nonempty action masses get the five-index rounding estimate of [Section 11.1](paper.tex#L2450).
3. The [primary calculator](certificates/verify.cpp) and [second grid calculator](certificates/grid_check.cpp) independently generate the schedule, aggregate costs and compare complete columns. The first tracks the intercept and downward slope of each affine run. The second solves the endpoint inequalities in the work coordinate and uses second differences with explicit jumps. It reuses translated outer cells only where the common quota and integer shift justify the operation. See [Appendix C.5](paper.tex#L3747).
4. Both grid programs call [prices.hpp](certificates/prices.hpp). The [scalar reconstruction](certificates/credits.cpp) has separate arithmetic and an analytic bound at time zero. The [curve audit](certificates/curve_check.cpp) obtains the candidate segments from the primary header as objects to check. It has its own endpoint calculations. It verifies the operational type-17 floor and tests the continuous restart chord by a cleared quadratic, including interior vertices. This differs from the primary integer square-root maximization. Both prices use the same mathematical inequalities and specified grids.
5. The [budget program](certificates/budget.py) uses Python integers and fractions to check each closed interval. It recomputes the band costs, combines the excess and income of the same representative, tests the convex quadratic at its clipped vertex, and accounts for the private-bit errors. The first 53 intervals attain their minimum income margin at an endpoint. C2 has an interior minimum at $700005/1039996$. Read [Section 12](paper.tex#L2745) for the reason a per-representative charge can be used only on that group's time.

## Reading the seven lines

| Line | Meaning |
|---|---|
| `PROFILE` | Two nominal endpoints, reservation fraction, representative step denominator, first length tick, and counts of countdown and band bins |
| `CASH` | Minimum income, maximum income, first length tick attaining the minimum and the maximum of $3G_r+2E_r$ |
| `SAMPLES` | Counts of representatives, active phase cells, positive tickets, affine runs and distinct action-index/quota pairs in that profile. This is exhaustive counting. |
| `END` | Endpoint, comparison income, extra charge, initial price and column sum |
| `PRICES` | Entire column for that endpoint |
| `END` and `PRICES` | The same fields for the second endpoint |

Income and extra charges use units of $10^{-9}$. The column units are $1/(2\cdot 10^9)$. The synthetic upper endpoint of C2 is checked as a record. The interval proof freezes its left prices. Each active cycle, jump point and clipped interval uses the conventions in [Appendix C](paper.tex#L3562). In particular a run that has already started can include a final quota endpoint even though a new run cannot start there.

## Expected totals and failures

| Quantity | Expected result |
|---|---:|
| Profiles | 54 |
| Representative records | 914,765 |
| Positive-ticket phase cells with quota | 3,669,306,978 |
| Positive ticket terms | 5,778,864,933 |
| Affine runs | 458,798,148,692 |
| Curve keys counted separately within each table | 5,582,806 |
| Distinct tuples including quota and mesh | 958,573 |
| Endpoint prices checked | 360,000 |
| Minimum income margin, A0 | 2402375921 / 4000000000000 |
| Minimum normalized pressure slack, T02 | 34885140643 / 1292714000000 |

The grid passes check all 359,892 positive-time price entries as well as all initial entries. [grid.json](evidence/grid.json) preserves the measured file digests and counts per table. The earlier measurement used `.test` for its seven-line ASCII files. This distribution names them `.txt` and preserves every byte. [local.json](evidence/local.json) records the second curve calculation. [Verification](verification.md) explains the separate roles of proof, replay and review.

If a file differs, first compare the manifest, the index and its two row digests. On a trusted, fixed input, the second aggregation compares the complete serialization. A changed pair of interior prices can preserve both the first price and total and still be detected. Do not suppress a failed assertion, lower a threshold or replace the claimed output with a newly computed value to obtain a pass.
