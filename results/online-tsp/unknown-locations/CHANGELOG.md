## v2 · exposition · 1 January 2027

Manuscript version 2. The revision develops the return-cost argument before the departure rule and separates the priority restriction from the two-release-time guarantee. The mathematical results and proofs are unchanged. [Paper](paper.pdf) · [Previous text](https://github.com/LamKappa/research-results/blob/44c133a609d4d4c7e99d57483333e61a4191921b/results/online-tsp/unknown-locations/paper.pdf) · [Verification](verification.md)

## v1 · initial · 23 December 2026

In closed online TSP with unknown locations, a request reveals its position only when it is released. The server must return to the depot. The deterministic 5/2 guarantee holds on every finite input, with polynomial total bit complexity and no advance count or end signal.

The paper also gives a transfer from static metric TSP and a converse for a specified service-priority class. The separate 29/12 guarantee is for at most two distinct release times.

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Lean theorem](formal/Result.lean#L75) · [Verification](verification.md).
