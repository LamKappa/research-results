# Reconstructing the Steiner Forest price certificate

The tables in Appendix G specify 243 small linear feasibility problems. This tool solves them from scratch. It needs the typeset paper and the Python sources here. It never loads an existing action table, solver state, Lean project or search log.

## Run from the paper directory

Install Poppler's **pdftotext** on the command path and use Python 3.10 or newer with NumPy and SciPy. The tested environment used Python 3.14.4, NumPy 2.4.4, SciPy 1.18.1 and Poppler 26.06.0. SciPy supplies HiGHS through its public `linprog` interface. A separate HiGHS installation is unnecessary.

Choose a **new** directory for the output. The following commands assume the original [exact verifier](../numbers/replay.py) is in `numbers/`. Run them in a clean working copy of the release.

~~~sh
python3 checker/regenerate.py --pdf paper.pdf --out rebuilt
python3 -BI numbers/replay.py --source rebuilt --out rebuilt/replay.json
python3 -BI checker/budget.py --replay rebuilt/replay.json
~~~

The generator refuses an existing output path. It writes three files in `rebuilt/checks/` after all leaves pass its integer substitution checks. The second command uses the original verifier unchanged, with **only the newly generated files** as certificate inputs. It checks the clock, exact prices, conservative rounding, eligibility and six negative controls. The third command checks the report against those files and recomputes the final error allowances. Both checks after generation use only the Python standard library.

## What comes from the paper

* [regenerate.py](regenerate.py) calls `pdftotext -layout`. It reads the 69 plan vertices, the exceptional value of λ at ID 44, the three ordered menus and the preorder subdivision strings. Roots 6 through 13 are single leaves. The parser locates tables by their headings and checks their shape. It requires the printed column order and text layer of this edition.
* Small constants are transcribed explicitly. `CLOCK` lists $n,m,N,i,\mu$ from the decision inequality and the stopping proof. `parameters()` records the group awards, response cap, two grids and parameters under “Parameters and exact restrictions”. The common denominator in [prices.py](prices.py) is $D_s=268435456000000$. Numeric file keys follow the verifier's format, including its fixed zero fields.
* The domains and bisections follow “Reproducing the tests” and Appendix G. For each price corner, use the ten ordered index pairs first for presence and then for absence. Repeated coordinates in distinct leaves receive independent variables. Clipping a grid index at three affects action lookup alone.
* [prices.py](prices.py) checks all 14 plan coordinates. It evaluates opposing menu maxima at the price corner, keeps the three unknown mixed alternatives separate and forms one set of early coefficients per branch. The simplex variables weight complete plans. The four coordinates needed as variables in the last-row inequalities are $c,x,y,D$.
* [regenerate.py](regenerate.py) builds the symmetric corner tests and the grid tests. SciPy's dual simplex solver proposes a feasible point with a search allowance of $8\cdot10^{-10}$ on monetary rows, tightened further on receipts and notifications. The code rounds the proposal to integer ticks and restores each simplex sum by adjusting its largest component. It tests the assembled inequalities with exact integers before writing. Acceptance still requires the independent replay. Floating-point solver status alone gives no mathematical guarantee.

The 13 roots and 230 splits give 243 leaves, 694 corner occurrences, 13,880 actions and 6,768 exact eligibility tests. The leaves share one `records.tsv` file with 473 lines. Each line is a single JSON integer or array. The reported minimum over 1,106,446 monetary tests for the supplied witness is
$-92235712619958909611/115292150460684697600000000000$.

## Comparing outputs

The earlier reconstruction reproduced all three files byte for byte. For this edition the printed tables and subdivision strings were read back from the new PDF and checked against the same inputs. The optimization was not rerun. See the [record](../verification/lp/prices.json). The digests below identify the specific witness used in the formal development. Different solver versions or numerical libraries can return different feasible points. Compare the printed digests before identifying a new table with that witness. The replay's negative controls also rely on particular properties of the supplied solution.

| File | SHA-256 |
| --- | --- |
| `clock.txt` | `96bd52a93ca5658ed89dd648bc1e622580f44cc35d58817e61b67688d99af337` |
| `parameters.json` | `84c64c6d0f29804f70711222c5a24401c701da0a771663288e4683be87e54ce3` |
| `records.tsv` | `b5cec98988e7e37c52285ebe6ab8cc92e484c4551722b40a1ce1d72720b67c93` |

## Final error allowances

Run `python3 -BI checker/budget.py` for the small rational calculation alone. The original arithmetic report retains a historical `120_sigma` diagnostic. That field does **not** verify the final structural allowance. The separate calculation uses $141\sigma_c=(100+1+40)\sigma_c$, $10/l\le10\varepsilon$ for irregular groups, another $10\varepsilon$ for the closed set and $10^{14}\cdot3\varepsilon$ for missing basic rows. It then adds the response loss $\sigma_c+\omega_c$, including both directions of the closure scan, before checking $p\beta_c+5\varepsilon<10^{-6}$. It also verifies the decision margin and depth multiplier. These programs check the stated finite calculations. They do not run the graph algorithm or rebuild the formal proof.

## Attribution

Adapted from the price search and arithmetic checks for [*A Deterministic 1.6563-Approximation for Steiner Forest*, version 1](https://github.com/LamKappa/research-results/tree/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum), maintained by Chang Xu (LamKappa). This edition adds PDF input, explicit parameter transcription, leaf reconstruction through SciPy, integer checks and a separate final budget calculation. The Python code is provided under [Apache 2.0](../licenses/Apache-2.0.txt). The documentation and original numerical data use [CC BY 4.0](../licenses/CC-BY-4.0.txt). Third-party software retains its own terms.
