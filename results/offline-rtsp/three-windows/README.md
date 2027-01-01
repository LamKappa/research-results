# A 2.087-Approximation for Closed Offline TSP with Release Times and Service Durations

**AI research candidate · offline-rtsp/three-windows/v2 · Manuscript version 2 · 1 January 2027**

We study the **closed offline traveling salesman problem with release times** (RTSP), also called the **single vehicle scheduling problem on graphs** (VSP) in its closed symmetric form. The vehicle knows every customer, distance, release date and service time in advance. Release dates constrain service at customers. Service is nonpreemptive and may take zero time. The goal is to serve everyone and return to the depot as early as possible. The approximation ratio in T1 is **2.086957717375** on every valid input.

This revision changes the exposition only. The [previous text](https://github.com/LamKappa/research-results/blob/6d11ad377063202e50942a83130b8ed049f39c09/results/offline-rtsp/three-windows/paper.pdf) and the [verification record](verification.md) distinguish the manuscript and evidence versions.

[Read the paper · 36 pages](paper.pdf) · [TeX source](paper.tex) · [Model](model.md) · [Verification](verification.md) · [Version history](CHANGELOG.md)

**Lean proof**  
[Full statement](formal/Candidate/Offline2087/Final.lean#L10) · [T1](formal/Candidate/Offline2087/Final.lean#L74) · [Expanded rational statement](formal/Candidate/Offline2087/ThreeWindows.lean#L21) · [Build guide](formal/README.md) · [Check summary](evidence/checks.json)

## What the algorithm guarantees

One fixed deterministic program returns an actual service permutation, service start times and the final depot time $A$. With $\mathrm{OPT}$ the minimum return time on the original instance,

$$
8000000000 A \le 16695661739 \mathrm{OPT}.
$$

The input is a rational symmetric metric, with nonnegative rational releases and durations. Distinct labels may share a site. The vehicle may wait, pass a site before release and serve it on a later visit. The number of distinct releases can grow with the input. A zero optimum gives zero output, including the empty case. The time bound is polynomial in the **total binary encoding length**. Its fixed constants and exponents are very large. The result is theoretical.

## Why three windows help

A customer visited early can become an attachment point for later work. If the entire subtree below that customer can already be served, an actual visit can replace the trip along its parent edge. Cutting that edge also changes the parity of both endpoints. The algorithm assigns a value to each eligible deletion that takes account of this repair.

The three windows are intervals reserved for walks in the early part of a local schedule. After each walk, the next one targets rewards that remain uncollected. The algorithm matches the remaining odd vertices once. Some components can then be completed immediately at a real attachment. A final circuit and a recovery forest serve the rest. A table retains one actual graph for all suffix bounds needed to control the last wait.

| Result | Where to read it | Where to check it |
| --- | --- | --- |
| T1, deterministic closed schedule | [Statement](paper.tex#L206) and [complete algorithm](paper.tex#L1503) | [Main program](formal/Candidate/Offline2087/Final.lean#L74) |
| T2, simultaneous suffix table | [Section 2.3](paper.tex#L404) and [Section 7](paper.tex#L1308) | [All finite comparison rows](formal/Candidate/Offline2087/FullCatalogue.lean#L26) |
| T3, one rooted walk with a weighted quota | [Section 4.3](paper.tex#L912) and [Appendix B](paper.tex#L1815) | [Output and bit cost](formal/Candidate/Offline2087/Plain.lean#L56) |
| Continuous price inequalities | [Sections 5–6](paper.tex#L964) and [Appendix C](paper.tex#L2167) | [Real-valued bound](formal/Candidate/Offline2087/RBounds.lean#L55) and [integer replay](certificates/README.md) |
| Alternative search for one walk | [Appendix D.1](paper.tex#L2323) | [Search](formal/Candidate/Offline2087/SlopeCertificate.lean#L36) and [walk](formal/Candidate/Offline2087/SlopeResult.lean#L74) |
| Second full algorithm, same ratio | [Appendix D.2](paper.tex#L2375) | [Descendant variant](formal/Candidate/Offline2087/Final.lean#L77) |

The [research path](research/route.md) records the transition from separate reward choices to a quota on distinct visits. The [shared source inventory](formal/README.md#reused-foundations) explains which static algorithms and proofs carry over from the known-location project.

## Comparisons and terminology

[Nagamochi, Mochizuki and Ibaraki](https://doi.org/10.1080/03155986.1997.11732334) allow a set of terminal vertices. The closed case returns to the start. [Yu, Golin and Zhang](https://doi.org/10.1007/s10951-021-00680-z) give the VSP formulation with service times. They use **TSPR** for the zero-service case. Their Theorem 1 gives a ratio below 5/2 for each fixed number of release times, with a bound tending to 5/2. Their Theorem 3 concerns a specific partition-based class. The [release-date delivery model of Archetti et al.](https://doi.org/10.1016/j.cor.2018.05.001) instead restricts departures according to availability of goods at the depot.

Two related AI research manuscripts consider customer locations known initially and dates learned only at release. Their guarantees are competitive ratios. The [deterministic 2.19 policy](https://github.com/LamKappa/research-results/blob/ce029784e2efebfb5118b05ed28d7cecb7ed66de/results/online-rtsp/known-locations/paper.pdf) can be simulated offline. The written proof of the [randomized 2.13 policy](https://github.com/LamKappa/research-results/blob/5559b5e0579c4241b79a1c33ef2e89c72b1b88fb/results/online-rtsp/known-locations-expected/paper.pdf) implies a deterministic **offline** 2.13 comparison. For a known fixed calendar, pad the private tapes to 256 fair bits and run every tape. The minimum return is at most the mean and every run is feasible in polynomial bit time. Enumeration costs a constant factor of $2^{256}$. It requires the calendar in advance. This comparison is outside the new Lean proof.

The three-window algorithm uses the static $3/2$ tour guarantee. It proves its offline bound independently of both competitive ratios. We make no claim of priority, optimality or a best-known bound.

## Building and citing the paper

The [TeX source](paper.tex) is self-contained. Use pdfLaTeX with Latin Modern and the packages listed in the preamble. Compile in a clean directory until the references are stable.

```sh
for pass in 1 2 3
do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -recorder -file-line-error paper.tex || exit 1
done
```

The reference output is 36 A4 pages. Fonts and TeX versions can affect line breaks and file hashes. The [verification record](verification.md) gives the exact inputs and the scope of the checks.

**Suggested citation**

> *A 2.087-Approximation for Closed Offline TSP with Release Times and Service Durations*. AI-generated research manuscript, version 2, 1 January 2027. [GitHub offline-rtsp/three-windows/v2](https://github.com/LamKappa/research-results/tree/offline-rtsp/three-windows/v2/results/offline-rtsp/three-windows). Theorem T1.

Chang Xu (LamKappa) maintains this release. [AI contribution and review](AI.md) · [Rights and attribution](LICENSE.md). Original text, figures and data use CC BY 4.0 where rights apply. Original Lean and supporting code use Apache-2.0. No human proof review is claimed. [Report errors or missing references](https://github.com/LamKappa/research-results/issues) with the tag, claim and first disputed step. Please keep private data out of reports.

## Human review and AI use

**1 January 2027.** The human contributor has reviewed the three-window method and understands how the offline algorithm works. This does not imply an understanding of every step in the proof.

For the AI-assisted proofs and their formal coverage, see the [Lean verification record](verification.md).
