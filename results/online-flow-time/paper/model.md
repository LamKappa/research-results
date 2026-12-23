# Model and information

[Result statements](README.md) · [Manuscript definitions](paper.pdf#page=2) · [Formal definitions](formal/OFT/Information.lean) · [Cost conventions](formal/OFT/Attempts.lean)

## Job-specific lists

A finite nonempty instance has distinct job IDs. Release times $r_j\ge0$ may coincide. At release, job $j$ announces a strictly increasing list $S_j$ of positive processing times. Its true size $p_j$ belongs to that list. At a candidate the job completes or continues. Completion feedback and the scheduler's own recorded service determine which candidates have already failed. There is no probabilistic promise.

For an integer $m\ge1$ and a real $\mu\ge1$, the class $\mathcal L(m,\mu)$ requires $|S_j|\le m$ and $\max S_j/\min S_j\le\mu$ for each job. This allows unrelated lists, release times and scales. It places no bound on size ratios across jobs. Using the first entry as a prediction gives realized multiplicative distortion at most $\mu$, with equality unnecessary.

## Physical model and benchmark

One unit-speed machine processes unweighted jobs, with lossless preemption. Cumulative service $y_j(t)$ is nondecreasing, zero through release and bounded above by $p_j$. Over any interval the sum of service increments is at most its duration. Completion $C_j$ is the first time at which service reaches the true size. A job that never completes incurs infinite cost. The objective is total flow time, $\sum_j(C_j-r_j)$.

In continuous time the upper witnesses serve a single job at a time. Lower bounds also permit idling and measurable processor sharing of total rate at most one. In slots, releases and processing times are integral and each unit slot is idle or devoted to one job. A numerical estimate may be real even in the slot model. The unit-speed offline optimum knows the entire instance. [SRPT optimality](formal/OFT/SRPT.lean) makes the offline value the same with or without time sharing, and with integral data a slotted optimum attains it.

## Advance information and randomness

The default policy learns neither the number of future jobs nor their releases or lists. All simultaneous events precede further service. For each fixed random tape, matching advance information and matching external events strictly before time $t$ force equal cumulative service at $t$ on each common ID. This comparison includes different eventual job counts. A policy may remember its own actions. The external events are arrivals, disclosures and completion reports.

The input is fixed independently of a policy's random tape. Expected cost on that input is divided by its offline optimum. The supremum ranges over inputs, and the infimum over policies in the specified class. Guarantees are absolute, with no additive term. The common-list lower construction can announce the whole release plan, list and input law. In the deterministic pair construction, future arrivals remain hidden even if the count and allowed span are supplied.

## Gradual revelation and estimates

In [operation flow time scheduling](https://doi.org/10.4230/LIPIcs.ESA.2026.128) (Lindermayr et al., ESA 2026, §2), the first length is revealed at release. When the current operation ends, the next length or job completion is revealed. The stages have at most $m$ positive lengths per job. Zero-length padding is skipped. The running class is the integer base-two logarithm rounded down of the largest length disclosed for the job so far. A chunk is a maximal run of operations at one class. The parameter $m_2$ is the maximum number of positive operations in a chunk.

A separate model also supplies a certified lower estimate $p_j^->0$ with $p_j^-\le p_j\le\mu p_j^-$. This estimate may fall inside an operation. A two-sided prediction can be divided by a known overestimate factor to obtain such a lower bound. The operations-only class uses neither a prediction nor a certified estimate.

A list scheduler can simulate the operations policy by exposing the first gap and one more gap after each unsuccessful candidate. The true stopping index remains hidden. This transfers upper bounds to lists and lower bounds to gradual revelation at the same speed.

With at most two operations, the first acts as a mandatory test that consumes service. [ESA 2026, §4](https://doi.org/10.4230/LIPIcs.ESA.2026.128) treats **scheduling with uniform obligatory tests** when the first lengths agree. A full pair also discloses the possible continuation length. The job-specific pair lower bound allows different first lengths. Optional tests, all-at-once releases and speed augmentation are distinct assumptions.

## Computational model

These are bounds on scheduling cost. There is no claim about implementation time, space or random-bit complexity. The formalization uses mathematical real numbers and finite-set choices. The disjoint-list lower bound allows real scales. Its integer conversion may change the time unit of the whole instance.
