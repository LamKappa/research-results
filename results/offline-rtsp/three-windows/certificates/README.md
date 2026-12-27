# Recomputing the price certificate

The signed data are in Table 1 of [paper.tex](../paper.tex). The two programs here check the finite inequalities of Appendix C and the rational arithmetic in Sections 6–7 and 2. The [Lean proof](../formal/README.md) checks the finite comparisons by a separate method and also proves their extension to the continuous domain.

From this directory with Python 3.10 or newer and a C++17 compiler supporting signed `__int128`, run

```sh
out=$(mktemp -d)
c++ -std=c++17 -O3 -fsanitize=signed-integer-overflow \
  -fno-sanitize-recover=signed-integer-overflow grid.cpp -o "$out/grid"
python3 -BI check.py "$out/grid"
```

[check.py](check.py) reads the six signed columns and two constant vectors from the TeX source. It checks each triangular cell's three vertex and three mixed coefficients using rational arithmetic and verifies the scalar savings with an integer square root. It passes the grid parameters, discounts, band prices and columns to [grid.cpp](grid.cpp). The latter enumerates all ordered pairs of nondecreasing triples, all opening indices and both discounts in band zero. Each program stops on failed comparisons. The programs encode the formulas explicitly. The parser expects the source layout of this edition.

| Check | Expected result |
| --- | --- |
| Triangle coefficients | 32,400 checks, minimum numerator 1,491 over 300,000,000,000 |
| Endpoint grid | 5,456 triples, 29,767,936 ordered pairs, 922,806,016 comparisons |
| Smallest endpoint gap | 20443015403827200000 over 5184000000000000000000000 |
| One minimizer | Band 3, triples (5,12,12) and (30,30,30) divided by 30, openings 0 and 3 |
| Schedule factor | 16695661739/8000000000 |

For the integer bounds, each of the two scaled maxima sums is at most 630. The scaled miss products are at most $6000^3$. The signed branch numerator in the program has magnitude below $2\cdot10^{15}$. Final products and differences have magnitude below $5\cdot10^{25}$. They use signed 128-bit arithmetic. All smaller operations are bounded by the displayed products or the input checks.

The checks can be completed with no LP solver or network connection. The last measurement used Python 3.14.4 and Apple Clang 17. A malformed table, invalid header, negative margin or parsing failure should be investigated against the [verification record](../verification.md). A zero gap would satisfy a non-strict comparison but differs from this edition's minima. These programs neither generate schedules nor establish the analytical coverage argument.
