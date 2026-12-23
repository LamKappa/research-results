# A 5/2-Competitive Algorithm for Closed Online TSP with Unknown Locations

**AI research candidate · online-tsp/unknown-locations/v1 · 23 December 2026**

In the closed online traveling salesman problem (OLTSP), each location becomes known at its release. The server knows neither future sites nor the number of requests, and receives no end signal. We give a deterministic $5/2$-competitive algorithm on every finite input, in polynomial total bit time. The offline server can move before any release.

We use the historical name *Homing On-Line Travelling Salesman Problem* (H-OLTSP) only for the shared return-to-origin objective. The [original formulation](https://doi.org/10.1007/s004530010071) assumes a known metric space. Here locations and release times are disclosed together, with no advance map.

[Paper](paper.pdf) · [TeX](paper.tex) · [Model](model.md) · [Verification and rebuild](verification.md) · [Research history](research/route.md)

| Paper | Guarantee | Lean proof |
|---|---|---|
| Theorem 1, pp. 1–4 | The shorter of a lifted Christofides tour and a Prim insertion tour, with timed departures, gives $2A\le5C$. | [Concrete controller](formal/Result.lean#L75) |
| Theorem 2, pp. 1–4 | Each deterministic polynomial-time static approximation of fixed rational ratio $\rho\ge1$ yields an online ratio $1+\rho$. | [Transfer](formal/Result.lean#L58) |
| Theorem 3, pp. 5–8 | In the specified priority class, online ratio $\beta$ yields static ratio $\beta-1+\eta$ for any fixed $\eta>0$. The infima differ by one. | [Reduction](formal/Companion.lean#L7) · [Both performance domains](formal/Scope.lean#L32) |
| Theorem 4, pp. 9–10 | With at most two distinct release times, a checkpoint and permission to mix the remaining requests give $12A\le29C$. | [Two-packet program](formal/TwoDates.lean#L122) |

Here $A$ is the completion time through the final return and $C$ is the offline optimum. All inequalities have zero additive term. The key estimate charges a batch released during an excursion to the offline suffix from its first actual service. That suffix already spans a tree with the depot as the final vertex.

For Theorem 3, on a two-batch calendar starting at time zero, an arrival after actual departure requires all initial services to precede any later-batch service. The policies must have readable service orders and operate on all calendars, even when their performance is measured only on calendars with at most two release times. Theorem 4 has a different scope. Its program takes one packet per distinct time and relies on the two-time promise.

The project started from an argument about suffix costs and a waiting rule. The formalization implements static calls, service times and frame replacement. The reverse proof uses copies sharing a depot. The last construction changes the remaining order at a vertex. Section 11 distinguishes the classical online waiting framework and static routing results from these arguments.

## Terminology and comparison

Ausiello, Feuerstein, Leonardi, Stougie and Talamo distinguish H-OLTSP from the open version in *Algorithms for the On-Line Travelling Salesman*, Algorithmica 29 (2001), pp. 560–581, especially pp. 562–563, [DOI 10.1007/s004530010071](https://doi.org/10.1007/s004530010071). Their server starts with the metric space known. In this paper, each row contains distances only to the depot and previously disclosed labels. The [model](model.md) specifies the information and bit-cost assumptions.

For the waiting comparison, see Section 11 of the [paper](paper.pdf), in particular references 1, 5 and 6. The comparison uses the stated guarantee for point requests, without predictions. The tree estimate in Lemma 1 uses a suffix ending at the depot. No extension to general pickup and delivery, or claim of optimality of the polynomial-time competitive ratio, is made.

## Cite and reproduce

*A 5/2-Competitive Algorithm for Closed Online TSP with Unknown Locations*. AI-generated research manuscript, Version 1, 23 December 2026. Stable tag `online-tsp/unknown-locations/v1`. Chang Xu (LamKappa) maintains the release. No human proof review or peer review is claimed.

The proof sources and computational dependencies are identified in the [verification record](verification.md). The project uses the pinned Lean 4.35.0 SDK and bundled Std. Python 3.10 or later suffices for the replay program. The paper uses pdfLaTeX, TikZ and newpx. In a clean copy of this directory, run

~~~sh
python3 -BI verification/replay.py
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode paper.tex || exit 1
done
~~~

Original text, figures, TeX and data use CC BY 4.0. Original Lean and code use Apache-2.0. The [license and attribution record](LICENSE.md) identifies the adapted layout and applicable third-party terms.

[AI roles and review limits](AI.md) · [Rights and reuse](LICENSE.md) · [Claim-level index](verification/declarations.md)
