# Closed Online Release-Time TSP with known locations

[Result and edition](README.md) · [Statement and proof](paper.pdf) · [Scope of verification](verification.md)

## Input and physical clock

One vehicle starts at the depot at time zero. Its initial data are a finite list of all customer labels, their sites, the depot, the complete symmetric distance matrix and all service durations. Distances form a metric on sites. Labels may coincide at a site or at the depot. Service durations are nonnegative and known. All numerical inputs are rational. Each numerator and each positive denominator is encoded separately in binary. No restriction to powers of two is imposed.

A release calendar assigns one finite nonnegative release time to each known label. A notice arrives exactly at that time. Until then the corresponding date is blank. At any time the vehicle can use the initial data, the clock, its position, past and current notices, services performed, the irrevocable part of its route and its private random bits.

Travel from site to site takes the given distance. The vehicle may wait or pass a site before eligibility. To serve a label, start at its site at or after release and stay there without interruption for its full service duration. Service of duration zero is allowed. A transit visit does not by itself perform a service. Every label must be served exactly once. Completion requires a return to the depot after service.

At a tie, all notices are recorded before any new decision. A notice received in transit cannot change the destination of the current leg. A notice received during service cannot interrupt it. No decision can retroactively start a leg or a service. An idle interval may end when its specified condition is met. The event channel provides no lookahead.

## Randomness and objective

The adversary may choose any calendar independently of the private tape, before sampling. It need not use a distribution. The private bits are independent and fair. The theorem's performance measure is the expected completion time over this tape for each fixed input. It does not cover a calendar revised in response to travel or private outcomes.

For the same initial data and tape, identical notice records up to and including a time must induce the same actions started through that time. Each tape must yield a feasible closed trip. The offline comparison knows the calendar and uses the same travel and service rules on the original instance. Its value is the minimum completion time. Waiting before a release and returning late are both included. The empty instance finishes at zero.

## Computation and related models

The algorithm is uniform. The worst-case bit bound on every tape is measured in total input length including the dates eventually disclosed. This size is a parameter of the analysis and is not an initial message. Computation and the physical clock are charged separately. All preprocessing, comparisons, random choices, simulated alternatives and output are part of the computational cost.

On common rational inputs with zero service duration this is closed [Online TSP with Known Locations (OLTSP-L)](https://arxiv.org/html/2210.14722v3#S3) with direct site-to-site travel. A setting in which sites are first disclosed upon release is different. Prediction-dependent, open-route and offline guarantees also have different hypotheses.
