# Comparison model

This is closed Online Release-Time TSP (RTSP) with known locations, known nonpreemptive service times and release times revealed online. The vehicle must return to its depot. The [result page](README.md) gives this edition's guarantee.

## Instance and information

A finite set of customer labels, their locations, a depot, the full symmetric distance matrix and each label's service duration are public at time zero. Distances are nonnegative, vanish on the diagonal and obey the triangle inequality. Labels may be co-located, including at the depot. Service durations are nonnegative and may be zero. All numerical inputs are rational. Numerators and positive denominators are encoded in binary. Denominators need not be powers of two.

Each label has a nonnegative release time. A notice reveals it when it occurs. At time $t$, the public record for each label is either its exact date $r_i\le t$ or a blank. Process all simultaneous notices before issuing commands at that time. There is no random arrival assumption. The guarantee quantifies over every finite valid calendar. Durations and locations that are first disclosed on release are outside this model.

For zero service times on common rational inputs, this is the closed variant of **Online TSP with Known Locations (OLTSP-L)** in [Bampis, Escoffier, Hahn and Xefteris, Section 3](https://arxiv.org/html/2210.14722v3#S3). The algorithm uses discrete committed moves between labels. A location prediction with error does not supply the promised exact matrix.

## Feasibility, output and comparison

The vehicle starts at the depot at time zero. Moving from one site to another takes the specified distance. Waiting is allowed. A visit before release is permissible. It leaves service outstanding. A service must start at the corresponding label at or after its release, and runs for the entire duration without interruption. Exactly one service per label is required. The empty instance finishes immediately.

The output is a time-ordered log of travel and service commands. Between actions the vehicle waits until the next timestamp. A notice during a move or service can change future commands. Actions already started keep their destination or full duration. At any time the known input and the record through that time determine the commands started through that time, including their order. They also determine the vehicle's location, any current commitment and its completed services.

The objective is the time of completion back at the depot. The comparator is an offline vehicle on the original input with the entire calendar known. For a fixed service permutation, direct travel and waiting until release give its earliest completion. The minimum over those permutations is attained, even when arbitrary waiting and detours are allowed. The online algorithm has no access to this minimizer. The competitive guarantee is a multiplicative inequality on each instance, also when the optimum is zero.

## Computational model

One fixed deterministic program has finite control and finitely many binary stacks. A step pushes one bit, pops a bit with an empty-stack branch, or halts. The distinct output stack is initially empty. The program receives a public message on a timed channel and emits an alarm and a timed list. The channel plays actions starting strictly before the next interrupt and, when all dates are known, plays the last list to completion. Wake-up on a notice is an input event. It gives no advance access to the next date.

Charge the complete input of each call, every machine step, the complete output including any superseded suffix, and one channel operation. These charges measure computational work. They do not advance the physical clock. The size parameter is the binary length of the customer count, the entire matrix, the service vector and all eventual dates in label order. The program never receives the future part or the eventual total length. See the [encoding](formal/Candidate/Encoding.lean#L61), [channel](formal/Candidate/Interface.lean#L63) and [physical feasibility predicate](formal/Candidate/Phys.lean#L48).

[Version-specific bounds](README.md) · [Proof checks and limits](verification.md)
