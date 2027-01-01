# A 2.19-Competitive Algorithm for Closed Online TSP with Known Locations

**AI research candidate · online-rtsp/known-locations/v2 · Manuscript version 2 · 1 January 2027**

We study **closed Online Release-Time TSP (RTSP)** with **known locations**, release times revealed online, and **known nonpreemptive service times**, including zero. The customer labels and symmetric distances are also known at time zero. T1 gives a **deterministic 2.19-competitive** policy on every rational instance. The same bit machine produces the feasible run in polynomial time. Locations disclosed only on release are outside this model.

This revision changes the exposition only. The [previous text](https://github.com/LamKappa/research-results/blob/ce029784e2efebfb5118b05ed28d7cecb7ed66de/results/online-rtsp/known-locations/paper.pdf) and the [verification record](verification.md) distinguish the manuscript and evidence versions.

[Paper · 57 pages](paper.pdf) · [TeX](paper.tex) · [Model](model.md) · [Original proof map](proof-map.md) · [Verification](verification.md)

**Lean entry points**  
[Fixed policy and execution](formal/Candidate/SealD.lean#L7) · [Existence theorem](formal/Candidate/SealD.lean#L12) · [Exact run statement](formal/Candidate/MeaningD.lean#L41) · [Restore and build](certificates/README.md) · [Check summary](evidence/checks.json)

## What T1 guarantees

A vehicle starts at its depot, can pass a location early, serves each label once after its notice or at that instant, and returns to the depot. For any finite calendar, including simultaneous events, its actual completion time satisfies

$$
100 A_{\mathrm{alg}}\le 219 \mathrm{OPT}.
$$

The comparator knows the whole calendar on the **original instance**. The algorithm has no predictions or random bits. A notice during a trip or a service may affect later commands. The current commitment remains in force.

One fixed program works for all input sizes. If $N$ is the total encoded bit length, including the eventual dates, the number of public messages is at most $2N+1$. A message has length at most $40N+5$. The total polynomial charge includes input, stack operations and all transmitted output, including commands later superseded. Computation is separate from the physical clock. The constants are very large. This is a theoretical algorithm with a formal proof and no extracted dispatch application.

## How a first visit can pay for a later one

An early visit may serve only some customers in a group. The policy retains a concrete walk for those still owed. It can reconnect missed marks along the unused arc or rebuild a connection with two kinds of eligible roots. The second option can shorten later travel while costing more now. The algorithm chooses the outward and return paths at a common junction with **both** costs accounted for.

The central comparison uses one suffix of the offline optimum to pay jointly for local work and the tour through remaining locations. Four batches summarize the local costs. On the chosen outward path at most three centers provide extra readings, and the first acceptable decision is binding. The proof rules out simultaneous failure on a single history of the vehicle.

For the execution order see Section 14 of the [paper](paper.pdf). Section 7.4 follows a decision through a second reading. Section 13.6 gives a complete eight-term example of the outer certificate. The [research path](research/route.md) explains the inherited ideas and changes prompted by verification.

## Which earlier result is comparable?

With zero service times on the common rational inputs this is closed **Online TSP with Known Locations (OLTSP-L)**. [Bampis, Escoffier, Hahn and Xefteris, Section 3](https://arxiv.org/html/2210.14722v3#S3) give the information model. Their [Theorem 3 and Algorithm 1](https://arxiv.org/html/2210.14722v3#S4) achieve the stronger ratio $3/2$ on general metrics by considering all service orders, with exponential time in general. Their [Section 8](https://arxiv.org/html/2210.14722v3#S8) gives a polynomial-time $5/2$ baseline for the closed case by waiting for every release and taking a Christofides tour.

T1 improves that polynomial-time baseline on the shared inputs and separately handles known positive service durations. We use the static $3/2$ bound. The [bounded-interface method of Traub, Vygen and Zenklusen](https://arxiv.org/abs/1907.10376v1) informed the ordered path tables. Near-optimal tours in the proof are restricted to a set of representatives with a tree-length bound on every subset. We make no claim of priority or global optimality.

## Reproducing the result

Run from a clean copy of this directory with Python 3.11 or later and a local C compiler. A pure Python alternative and the exact SHA-256 conventions are in the [restoration guide](certificates/README.md).

```sh
python3 -IB certificates/restore.py build ../rtsp-proof
```

This restores and checks all 3,442 original source and configuration files. The compact `formal/` directory alone omits generated proof terms. After restoration, with Lean 4.35.0 installed, the proof build is

```sh
cd ../rtsp-proof
LEAN_NUM_THREADS=1 lake --no-cache --wfail build +Candidate
```

Specify `+Candidate`. The default Lake target is `Research`. The [verification record](verification.md) distinguishes the two source identities, the independent staged build and supplemental kernel replays. Allow many hours for the proof checks.

## Building and citing the paper

The [TeX source](paper.tex) is self-contained. Use pdfLaTeX with Latin Modern and the packages listed in the preamble. Compile in a clean directory until the references are stable.

```sh
export SOURCE_DATE_EPOCH=1798761600 TZ=UTC
for pass in 1 2 3
do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -file-line-error -recorder paper.tex || exit 1
done
```

The reference build has 57 A4 pages. Other TeX and font versions can change the bytes and line breaks.

**Suggested citation**

> *A 2.19-Competitive Algorithm for Closed Online TSP with Known Locations*. AI-generated research manuscript, version 2, 1 January 2027. [GitHub online-rtsp/known-locations/v2](https://github.com/LamKappa/research-results/tree/online-rtsp/known-locations/v2/results/online-rtsp/known-locations). Theorem T1.

Chang Xu (LamKappa) maintains this release. [AI contribution and review](AI.md) · [Rights and attribution](LICENSE.md). Original text, figures and data use CC BY 4.0 to the extent rights are held. Original Lean and supporting programs use Apache-2.0. No human proof review is claimed. To report an error, use the repository issue tracker with the version, the first disputed step and a minimal non-sensitive example.

## Human review and AI use

**1 January 2027.** The human contributor has reviewed and understood the main algorithmic framework. Some technical proof details were developed using AI tools and verified in Lean. The contributor did not independently check those details line by line. [Scope of the Lean checks](verification.md).
