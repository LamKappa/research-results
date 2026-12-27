# Closed offline TSP with release times and service durations

One vehicle starts at a depot at time zero. All customers, their locations, symmetric metric distances, release times and service durations are known in advance. Each customer label must be served once at its site. Different labels can share a site, including the depot. Distances, release times and durations are nonnegative rationals.

Moving from one site to another takes their distance in time. Waiting, revisiting and passing an unreleased customer are allowed. Service starts at or after the customer's release and occupies the vehicle for the full duration without preemption. A visit need not be a service. After all service the vehicle must return to the depot.

The objective is the final return time. The benchmark is the minimum over all feasible closed runs on the original data, including schedules with real waiting times. There is no restriction on the number of distinct releases. The empty instance and zero optimum are included.

## Computational model

The input consists of the customer count, a complete distance matrix including the depot, a service table and a release table. Rationals are encoded by binary numerators and positive binary denominators. The input size counts all fields. Computation and the vehicle's physical clock are separate.

A schedule specifies the service order, start times and final return time. Direct legs and waiting as needed realize it. Bit cost includes reading, decisions, arithmetic, constructing the order and writing the output. The guarantee compares the output of the same fixed deterministic algorithm on every valid input to the attained optimum.

See the [result page](README.md) for this edition's coefficient and resource bounds.
