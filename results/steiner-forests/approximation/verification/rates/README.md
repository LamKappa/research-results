# Price data and exact verification

This directory contains all public response data used by [Section 12](../../paper.tex) of *A 1.67835-Approximation for Steiner Forest*, v3. The data choose prices and responses inside the algorithm. The additional numbers in each leaf are certificates for inequalities about a hidden comparison forest. They give no information about an input instance.

## Reproduction

From the directory containing the paper run

~~~sh
python3 -BI verification/check_rates.py --negative
~~~

The command uses only the Python standard library. It writes the full JSON result to standard output and uses temporary directories for generated files and negative controls. The [saved output](../rates.json) records the exact minima and their integer coordinates. The [inventory checker](../verify.py) compares this output with the saved file. All arithmetic checks require assertions enabled.

## Inputs

* [config.json](config.json) gives the constants and ordered plan vertices. Divide raw integers by $10^{11}$. Read the lists `n`, `p`, `c` as ordinary, priority and upgrade. Their 21, 48 and 68 entries use the order $(c,x,y,z,U)$. Plan indices start at zero. At a vertex the positive allowance is the positive part of $c$. Average this allowance with the same weights as the other entries.
* [tree.tsv](tree.tsv) is a two-column file with no header. Its first column numbers the nodes from one in preorder. The second column stores a split or a leaf. The stream has six roots, in class order 1, 0, 2, 3, 4, 5. A value `s` or `f` splits the corresponding integer interval at the floor of its midpoint. Read the left subtree before the right one. Both children include the midpoint in the proof. A query at equality takes the left child.
* A leaf has form `[switch, numbers, mixtures]`. The switch is a bit. The first three numbers give $g,D,D^\perp$. The rest are organized by states A, H, L, X, N. Class 2 has just A and H. Each state starts with $v,t$. The flexible states of class 1 then carry durations for each allowed triple of bits, in lexicographic order. Use both values of the first bit. The second varies only in A. The third varies only if the lower endpoint of $s$ exceeds the upper endpoint of $f$. Read the first duration when that inequality holds and the second when the first bit is one. Missing durations are zero. A redundant cap choice uses the same witness.
* For a present state of class 0 read one ordinary mixture. In class 1 read two mixtures, first for an actual last label, then for a missing label. The first list is the upgrade list only in A with the switch set. All other class 1 mixtures use the priority list. Other classes use the zero plan. A mixture has at most eight pairs of index and strictly positive mass. Their masses sum to $10^{11}$. Products and convex combinations retain their exact denominators.
* [quote.py](quote.py) reads the internal price and fraction as integers or rational numbers, with Boolean flags and a state letter. The tariff is read before computing the closure. For a present, notified ordinary row with price between the two caps, the response changes while the tariff stays fixed. This is a table reader only.

## What is checked

| Code | Test |
| --- | --- |
| [engine.py](engine.py) | Conservative bounds for closed boxes, integer arithmetic including directed rounding of scalar envelopes, exact plan mixtures, all switches, statuses and cap choices. |
| [independent/direct.py](independent/direct.py) | A separate parser and formula evaluator. It reads no routines from the first checker. It tests the distinct corners, additional interior prices for the capped relief, and both membership choices for earlier pairs. |
| [independent/slopes.py](independent/slopes.py) | Uses the separate parser and expands the other-position inequality into a constant and two slopes for every plan vertex. It chooses the minimizing endpoints by sign and compares the eight minima against the direct calculation. Its argument is a file containing the direct output. |
| [independent/entry.py](independent/entry.py) | Compares the public decoder with the second parse, checks every split and leaf address and tests queries at centers, corners, ties and both outer price caps. |
| [descent.py](descent.py) and [independent/gap.py](independent/gap.py) | Exact coefficient and recursion-depth tests. Each takes the mathematical error bounds as inputs to the arithmetic. |
| [emit.py](emit.py) | Generates the plan vertices, 376 files of checked subtrees and one tree assembly. The wrapper compares all 378 generated files with the [Lean modules](../../formal/RP/SF167/). To run this writer alone, supply the path of a directory that does not yet exist. |

The short tags in the direct calculation identify test families. Match them by meaning, since the manuscript numbers its equations independently.

| Tag prefix | Formula in Section 12 |
| --- | --- |
| 40 | Early crossings in the four columns |
| 42 | Receipts and the last row, including its missing-label case |
| untyped, n-plan | Basic payments for other positions |
| 43a, 43b | Designated and undesignated positions, respectively, at all four breakpoints |
| 44, 45 | Known and unknown two-owner positions |
| 3known, 3unknown | Three participants with three crossings |
| 46 | Wider records |

[The formal checker](../../formal/RP/SF167/MixedRules.lean#L74) uses exact rational functions. [Enclosure](../../formal/RP/SF167/CoverTable.lean#L20) and [the leaf implication](../../formal/RP/SF167/Certificate.lean#L54) connect the finite data to all admissible rational queries. Counting successful tests alone cannot give this implication.

## Damaged certificates

The negative run changes only temporary copies. It repeats a node number, removes a child, adds an extra record, appends a null and trailing junk, shortens a mixture by one integer unit, exceeds a duration bound, adds an unused null mixture, changes a switch to floating point or Boolean, sets both active responses in one leaf to zero, and raises one value of $g$ by $10^{-11}$ in a different leaf. The last two errors preserve the basic numeric ranges and fail the first early-crossing inequality. The final test also evaluates the changed sign at a strict interior point of the box. All eleven tests call the arithmetic engine without the input hash checks. They cover the listed changes only.
