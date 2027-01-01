# Online TSP with known locations

**[A 2.19-Competitive Algorithm for Closed Online TSP with Known Locations](known-locations/README.md)** · v2 · Paper v2 · AI research candidate

[Paper (PDF)](known-locations/paper.pdf) · [LaTeX](known-locations/paper.tex) · [Model](known-locations/model.md) · [Lean theorem](known-locations/formal/Candidate/SealD.lean#L9) · [Reproduction and checks](known-locations/verification.md) · [Contributions](known-locations/AI.md) · [History](known-locations/CHANGELOG.md)

**[A Randomized 2.13-Competitive Algorithm for Closed Online TSP with Known Locations](known-locations-expected/README.md)** · v2 · Paper v2 · AI research candidate · Lean formalization is incomplete.

[Paper (PDF)](known-locations-expected/paper.pdf) · [LaTeX](known-locations-expected/paper.tex) · [Proof and checks](known-locations-expected/verification.md) · [Certificates](known-locations-expected/certificate-guide.md) · [Model](known-locations-expected/model.md) · [Contributions](known-locations-expected/AI.md) · [History](known-locations-expected/CHANGELOG.md)

## What does the server know?

The input to this closed online release-time TSP (Online RTSP) includes every customer, the symmetric metric and the service durations at time zero. Only release times are hidden. The vehicle may travel before a release, but it must wait for that release to start service. Once started, service continues to completion. Several labels may share a location.

**Deterministic policy.** One deterministic policy completes service and returns to the depot within **2.19** times the offline optimum on the original input. The comparison includes travel, waiting and service. There is no additive term, even when the optimum is zero. Total computational work is polynomial in the binary input length and is measured separately from elapsed travel and service time.

**Randomized policy.** Fix the release schedule independently of the algorithm’s private random choices. The expected time through the last return is at most **2.13** times the same offline optimum. This bound does not apply separately to each random seed or to an adversary reacting to those choices.

## Comparing the guarantees

When service durations vanish, the closed case falls within online TSP with known locations (OLTSP-L). [Bampis et al., pp. 19–20](https://arxiv.org/pdf/2210.14722v3#page=19) distinguish a 3/2 guarantee without a polynomial running-time bound from a polynomial 5/2 guarantee obtained by waiting for all releases. The latter is the relevant comparison on this common subclass. The policy here uses the initial location information. It gives no guarantee for unknown locations revealed only at release.

## Deterministic proof

The [policy and its execution](known-locations/formal/Candidate/SealD.lean#L9) and [existence theorem](known-locations/formal/Candidate/SealD.lean#L12) refer to the same algorithm. Start with the [verification guide](known-locations/verification.md) before building. Generated certificate modules must be reconstructed locally. The formal bounds do not imply a practical running time.

## Randomized proof

The [verification record](known-locations-expected/verification.md) separates written arguments from finite computations. The [replay guide](known-locations-expected/certificate-guide.md) explains how to regenerate the numerical bounds for the [54 profiles](known-locations-expected/certificates/index.tsv). The quick check assumes the saved prices. Only the full check recomputes them with both programs. Lean formalization is incomplete.

## AI research path

### Path known-locations

**A 2.19-Competitive Algorithm for Closed Online TSP with Known Locations**

[Research record and sources](known-locations/research/route.md) · [Paper](known-locations/paper.pdf) · [Verification](known-locations/verification.md)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/research/online-rtsp/known-locations/bea85f0db2727793-dark.png">
  <img src="../../assets/research/online-rtsp/known-locations/bea85f0db2727793-light.png" alt="Research path for A 2.19-Competitive Algorithm for Closed Online TSP with Known Locations">
</picture>

### Path known-locations-expected

**A Randomized 2.13-Competitive Algorithm for Closed Online TSP with Known Locations**

[Research record and sources](known-locations-expected/research/route.md) · [Paper](known-locations-expected/paper.pdf) · [Verification](known-locations-expected/verification.md)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/research/online-rtsp/known-locations-expected/b66135d295aaf67c-dark.png">
  <img src="../../assets/research/online-rtsp/known-locations-expected/b66135d295aaf67c-light.png" alt="Research path for A Randomized 2.13-Competitive Algorithm for Closed Online TSP with Known Locations">
</picture>

[All research paths](../../RESEARCH.md)
