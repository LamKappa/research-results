# Numerical certificate

**AI research candidate · steiner-forests/integer-optimum/v1**

The price rule and stopping clock are fixed before receiving a graph. The local tests cover continuous regions through the interpolation arguments in Sections 14–16 of the [paper](../paper.pdf). The graph proof explains why those tests apply at the actual positions. The data below can be checked without the search procedure used to find the rule.

## Reproduce the calculation

From the [release root](../README.md), use Python 3.10 or later and its standard library.

~~~sh
python3 -BI verify.py --numbers
~~~

The driver writes temporary output, checks the input hashes, compares the parsed results with [replay.json](replay.json) and [bind.json](bind.json) after separating the run-specific hash fields, and requires byte identity for [lean.txt](lean.txt). The two programs are independent of the price search. Neither runs the full forest algorithm.

| Input | What to check |
| --- | --- |
| [Clock](checks/clock.txt) | Read $n,m,N,i,\mu$ in this order. The two breakpoints use the ranges $0\le j<n$, $n\le j<m$ and $m\le j<N$. The middle suffix has $i$ steps. |
| [Constants and plan vertices](checks/parameters.json) | Divide fixed-point values by $268435456000000$. The three menus contain 25, 26 and 57 vertices. A plan is a convex combination of all fourteen coordinates of its vertices. |
| [Price data](checks/records.tsv) | The table has no header. Each of the 473 rows has one field, a JSON integer or array. The 13 roots are encoded in preorder. Each integer splits two corners at their midpoint. Each leaf gives a flag and the action data per corner. The 230 splits give 243 leaves and 694 corner occurrences before padding. |
| [Independent arithmetic](replay.py) | Verify subdivision, choices, budgets, ordered notifications, price and probability interpolation, all monetary tests and the clock. Check both exact and conservatively rounded arithmetic. |
| [Lean data comparison](bind.py) | Reconstruct the entries, source tokens, root subdivisions and clock references. Check the enclosing inequalities for the opposing prices. The [manifest](lean.txt) identifies 530 files relative to [the proof directory](../formal/RP/SF165). |

The exact replay has 1,106,446 monetary checks, including 103,667 negative values. The minimum is about $-8.000173 \times 10^{-10}$. The proof explicitly allows a shortfall of $\sigma=805336/268435456000000$ in money. All 6,768 lower-bound eligibility tests are exact. Nothing is inferred about eligibility from a monetary tolerance. The Lean representation repeats some corners to use three slots on a segment or a point. Counts with repeats and checks without repeats differ.

Six negative controls exercise the verifier. They include a one-unit change in the first response, a nonzero response at the price cap, altered plan mass, an incomplete subdivision, a changed clock multiplier and a changed capped commitment. These tests check the specified corruptions only.

## Which coefficients enter the proof

The structural budget uses $101\sigma+40\sigma=141\sigma$. The [proof of the structural margin](../formal/RP/SF165/Ledger/Remainder.lean#L53) and [decimal checks](../formal/Audit/Decimal.lean#L84) give its exact use. The diagnostic field `120_sigma` in the arithmetic replay is an earlier scalar calculation. It is not the structural allowance in the theorem.

The public response uses [repeated maximum closures](../formal/RP/SF165/Joint/Tally.lean#L16). The separate loss is $\sigma+2.02 \times 10^{-14}$ per unit of total duration. The full contribution after scaling and price rounding is below $10^{-6}$ by the [combined test](../formal/Audit/Decimal.lean#L90). The [clock coefficient](../formal/Audit/Decimal.lean#L77) is at most 1.656287368998137. This intermediate calculation uses the original purchase parameter of 1.6563 throughout. The guarantee of the recursive algorithm is **1.6563**.
