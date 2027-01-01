# Offline release-time TSP

**[A 2.087-Approximation for Closed Offline TSP with Release Times and Service Durations](three-windows/README.md)** · v2 · Paper v2 · AI research candidate

[Paper (PDF)](three-windows/paper.pdf) · [LaTeX](three-windows/paper.tex) · [Lean theorem](three-windows/formal/Candidate/Offline2087/Final.lean#L74) · [Verification](three-windows/verification.md) · [Certificate](three-windows/certificates/README.md) · [Model](three-windows/model.md) · [Contributions](three-windows/AI.md) · [History](three-windows/CHANGELOG.md)

## What is known at departure?

In **closed offline release-time TSP** (Offline RTSP), the vehicle knows every location, release time and service duration before it leaves the depot. An early visit does not count as service. The vehicle may come back later or wait. Once it starts a job it must finish it. The objective is the time of the final return to the depot.

For finite symmetric metrics with rational distances and nonnegative rational release times and service durations, the algorithm returns a service order, the start time of each service and the final return time. It is deterministic and polynomial in the total input bit length. The fixed constants are large.

## What the factor means

The exact guarantee is **ALG ≤ 2.086957717375 × OPT**, where OPT may use arbitrary real waiting times. The label **2.087** rounds the factor up. If OPT is zero, the algorithm returns at time zero.

The three windows belong to the algorithm. The input can have arbitrarily many distinct release times. The proof bounds the remaining travel for every relevant suffix of a single route. This matters because the last wait can occur at different points on that route. A [two-customer example](three-windows/formal/Candidate/Offline2087/Waiting.lean#L107) shows why waiting alone is misleading. A shortcut increases the wait from 98 to 99 yet brings the return forward from 104 to 102.

[Full output and timing specification](three-windows/formal/Candidate/Offline2087/Final.lean#L10) · [Rational formulation](three-windows/formal/Candidate/Offline2087/ThreeWindows.lean#L21) · [Main proof](three-windows/formal/Candidate/Offline2087/Final.lean#L74) · [Variant](three-windows/formal/Candidate/Offline2087/Final.lean#L77) · [Rebuild in Lean](three-windows/formal/README.md#rebuild)

## Related models

[Yu, Golin and Zhang](https://doi.org/10.1007/s10951-021-00680-z) study this closed single vehicle scheduling problem on graphs (VSP). Their bound depends on the number of distinct release times. Their lower bound concerns partition-based algorithms. When all service durations vanish, the model is the traveling salesman problem with release times (TSPR).

In the [online papers with known locations](../online-rtsp/README.md), the vehicle learns each release time as it happens. Here the full calendar is input. The **2.087** factor is an offline approximation guarantee. We make no claim of priority or a best-known ratio.

## AI research path

[Research record and sources](three-windows/research/route.md) · [Paper](three-windows/paper.pdf) · [Verification](three-windows/verification.md)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/research/offline-rtsp/three-windows/a9d47a8a45f0134d-dark.png">
  <img src="../../assets/research/offline-rtsp/three-windows/a9d47a8a45f0134d-light.png" alt="Research path for A 2.087-Approximation for Closed Offline TSP with Release Times and Service Durations">
</picture>

[All research paths](../../RESEARCH.md)
