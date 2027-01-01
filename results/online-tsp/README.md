# Online TSP with unknown locations

**[A 5/2-Competitive Algorithm for Closed Online TSP with Unknown Locations](unknown-locations/README.md)** · v2 · Paper v2 · AI research candidate

[Paper (PDF)](unknown-locations/paper.pdf) · [Earlier text · Hexagon 2612.07079v1](https://hexagonmath.org/2612.07079v1) · [LaTeX](unknown-locations/paper.tex) · [Lean theorem](unknown-locations/formal/Result.lean#L75) · [Verification](unknown-locations/verification.md) · [Model](unknown-locations/model.md) · [Contributions](unknown-locations/AI.md) · [History](unknown-locations/CHANGELOG.md)

## What arrives online?

Each request reveals its time and its distances to the depot and all previously revealed points. The server starts at the depot and must return. Service is instantaneous. The offline optimum may travel before a release. The online server gets no prediction, request count or signal that the final request has arrived.

The return requirement is the **homing** objective in [H-OLTSP](https://doi.org/10.1007/s004530010071). Ausiello et al. assume a known ambient metric. Here the server initially has only the depot and learns each distance row at release.

## Four guarantees and their limits

| Claim | Scope | Lean |
|---|---|---|
| **5/2** | Every finite input in a symmetric metric. The deterministic algorithm uses polynomial total bit time. | [Theorem 1.1](unknown-locations/formal/Result.lean#L75) |
| **1 + ρ** | A deterministic polynomial-bit-time static metric TSP algorithm with a fixed rational ratio ρ ≥ 1 gives an online algorithm. | [Theorem 1.2](unknown-locations/formal/Result.lean#L58) |
| A converse up to any fixed positive slack | A restricted class that gives priority to the old requests after departure and has a readable service order. The paper specifies both performance domains. | [Theorem 5.1](unknown-locations/formal/Scope.lean#L32) |
| **29/12** | At most two distinct release times, with all requests at one time arriving together. A checkpoint lets the server reorder the remaining work. | [Theorem 9.1](unknown-locations/formal/TwoDates.lean#L122) |

## Where the bound comes from

The offline server can reach a future request before it is released. A final batch can therefore cost the online server a round trip even when the offline server only has the return journey left. Starting at the first actual service of the batch, the offline route still spans a tree to the depot. The algorithm uses that comparison by choosing between two tours.

[Ascheuer, Krumke and Rambau](https://doi.org/10.1007/3-540-46541-3_53) introduced the SmartStart waiting framework. See also [Liang et al., §4](https://arxiv.org/html/2507.12822v1#S4) for the approximation-dependent analysis. The [known-location model](https://github.com/LamKappa/research-results/blob/ce029784e2efebfb5118b05ed28d7cecb7ed66de/results/online-rtsp/known-locations/model.md) gives the server customer locations in advance. The information available to the server differs between these models.

## AI research path

[Research record and sources](unknown-locations/research/route.md) · [Paper](unknown-locations/paper.pdf) · [Verification](unknown-locations/verification.md)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/research/online-tsp/unknown-locations/782b4227c2887cca-dark.png">
  <img src="../../assets/research/online-tsp/unknown-locations/782b4227c2887cca-light.png" alt="Research path for online-tsp/unknown-locations">
</picture>

[All research paths](../../RESEARCH.md)
