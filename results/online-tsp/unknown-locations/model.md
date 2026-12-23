# Closed online TSP with unknown locations

## Requests and information

This is the return-to-origin objective of the homing variant (H-OLTSP). The server starts at the depot at time zero and moves at unit speed. It receives no advance description of the ambient metric. The [terminology note](README.md) identifies the historical model and its information assumptions. Inputs are arbitrary finite sequences in nondecreasing release order. A row carries the next positive integer index, the release time and one distance to the depot and to each preceding label. The input gives no unreleased sites, future times, count, size bound, prediction or end signal. The server learns a point and its time together at release. Input order fixes ties. At each time all notifications precede any new dispatch.

Times and distances are nonnegative rationals in binary. Distances are symmetric, have zero diagonal and satisfy the triangle inequality. Distinct labels may be at distance zero, including at the depot. Identifying zero-distance sites gives the underlying metric. The static interface takes only a matrix of distinct sites with depot first and returns an order of all nondepot indices.

## Service and performance

A label is served once, at its site at or after release. Service takes zero time and is an explicit action. Passing a point need not serve any label there. Records include rational times and preserve the order of simultaneous services. The server may wait. Travel must fit between actions and cover the initial and final depot legs. Completion includes the final return. Empty input costs zero.

The offline optimum knows the whole calendar, may travel before releases and obeys the same service and return requirements. Taking the earliest possible times for each fixed service permutation realizes the benchmark. The online guarantee is absolute, deterministic and pointwise on realized finite inputs, including inputs chosen in response to earlier actions.

## Event and bit conventions

Machine transitions and bit traffic are charged separately from elapsed physical time. A fixed finite control operates binary stacks. Messages use self-delimiting codes. The physical device runs absolute timed commands and respects the event ordering above. It supplies no future-dependent data.

- The general controller receives one row together with the previous complete output frame. At a tie the device processes successive rows before dispatch. A new command cannot cancel a started trip.
- The priority condition concerns a calendar with an initial batch at zero followed by one further batch. If the server has been away from the depot strictly before the second release, all initial services must precede all services of the second batch. No intermediate depot visit is required. Every policy in this class is feasible, causal and polynomial on every calendar. A polynomial-time recorder updates its frame on each row. A polynomial-time reader recovers the actual service order if that prefix receives no further input. The observer cannot signal silence to the policy.
- The checkpoint algorithm assumes at most two distinct release times. One input packet contains all rows of a single time. The server has no information about whether a second packet will appear. This algorithm is free to mix the batches after its initial segment.

See the [result page](README.md) for the guarantees and the [verification record](verification.md) for the corresponding programs and scope.
