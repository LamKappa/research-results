# Lean proofs of the flow time bounds

[Statement index](../README.md) · [Manuscript](../paper.pdf) · [Scope and checks](../verification.md) · [Module root](OFT.lean) · [Print statements and axioms](Verify.lean)

This is a Lake project. It formalizes mathematical schedules and absolute competitive ratios. Its decision rules use real numbers and finite-set choices. No complexity bound for executing an implementation is claimed.

## Build

Use Lean and Lake from [the pinned toolchain](lean-toolchain). [The manifest](lake-manifest.json) fixes the nine Git revisions, including Mathlib. Start in this directory with a clean environment and keep the manifest intact.

~~~sh
unset LEAN_PATH LEAN_SRC_PATH LEAN_SYSROOT LAKE_HOME
export LEAN_NUM_THREADS=1
lake --no-cache build
lake env lean -j1 Verify.lean
~~~

A new machine needs the locked dependencies. If the corresponding Mathlib build artifacts are unavailable, building dependencies from source can take considerably longer. Where a Mathlib cache is desired, the usual optional preparation is `lake exe cache get`. The two recorded builds started with empty project output directories and reused locally available third-party packages and compiled library artifacts. Neither tested a new download of those packages.

The verification file prints the principal statements and their transitive axiom sets. Successful elaboration checks proofs quantified over the specified domains.

## Main entry points

Names below have the prefix `OFT.`. A source link goes to the declaration. The accompanying [model](../model.md) explains the public inputs.

| Claim | Lean entry | Reading the statement |
|---|---|---|
| T1 | [T1](OFT/Main.lean#L45) · [uniform_T1](OFT/Comparisons.lean#L44) | The Boolean arguments are slot time, early disclosure and a common list. All false gives the general real-time class. Setting the last two to true gives the announced common-list subclass. One witness precedes all parameters. |
| T2 | [T2](OFT/Sequential.lean#L27) · [T2_any_ties](OFT/Ties.lean#L87) | The bound holds at every time and against any completed feasible comparator. The arbitrary-tie result is a path statement. [Execution](OFT/Execute.lean#L106) constructs the schedule of a sound dispatcher. |
| ESA operations | [Padded.ESA_uniform](OFT/Visible.lean#L83) · [Padded.ESA_quarter_uniform](OFT/Visible.lean#L98) | Only positive operation records are compared. The carriers can have different cardinalities and zero padding can differ. The second rule prefers a shortest active operation when choosing within a waiting class. |
| T3 | [T3](OFT/Families.lean#L62) · [T3_disjoint](OFT/Families.lean#L75) | Family suprema may be infinite. The second statement uses pairwise disjoint real scalings of one fixed list. [Integer conversion](OFT/Clear.lean#L90) permits changing the base unit. |
| T4 | [T4](OFT/T4.lean#L39) · [T4_shared](OFT/Shared.lean#L47) · [T4_no_estimate](OFT/StepLower.lean#L73) | The certified estimate and operation-only results have separate input classes. The shared witness uses one initial length and estimate per instance. [Unit chains](OFT/UnitChain.lean#L58) suffice without an estimate. |
| T5 | [T5_small](OFT/Fixed.lean#L41) · [T5_equal](OFT/T5.lean#L71) · [T5_disjoint](OFT/T5.lean#L82) · [T5_pair](OFT/T5.lean#L97) | Exact means equality for the two policy classes. A size pair $a,H$ is represented by gaps $a,H-a$. The disjoint upper and lower statements allow real time. |
| T6 | [T6](OFT/KnownCount.lean#L65) · [Pair.T6_known](OFT/Counted.lean#L47) | The label count is chosen before the deterministic policy. The bad input may depend on the policy. The two information modes are job-specific pairs and sequential disclosure, both with unannounced future jobs. |

## How to follow the formal argument

**Information.** [Input, policy and external records](OFT/Information.lean#L85) distinguish the physical chain from what is disclosed. The rule runs on visible natural-number IDs only. [Uniformity](OFT/Uniform.lean#L26) and [unseen_extension](OFT/UnknownCount.lean#L19) let one input contain extra unreleased jobs. [Sequential simulation](OFT/Disclosure.lean#L77) derives equal disclosure histories from equal completion reports on compatible public prefixes.

**Cost.** [Feasible](OFT/Model.lean#L27) records cumulative service and actual first hits. [Attempt](OFT/Attempts.lean#L38) also allows noncompletion. A zero completion field encodes a missing hit, whose cost is infinity in [eFlow](OFT/Attempts.lean#L49). The finite queue integral and [slot sum](OFT/Slots.lean#L46) are applied to completed trajectories. [Measurable rates](OFT/Rates.lean#L42) imply the required interval capacities. [Optimality](OFT/SRPT.lean#L100) and [attainment](OFT/Attempts.lean#L28) justify comparison to a true same-speed optimum.

**Which dispatcher is uniform?** The statement named T2 compares histories on a fixed carrier. For an arbitrary pair of finite job sets, use [named_dispatch](OFT/NamedStack.lean#L52) and [named_exec](OFT/Aligned.lean#L67) with [T2_dispatch](OFT/Sequential.lean#L16). The [stability proof](OFT/NamedStack.lean#L80) and [uniformity theorem](OFT/Uniform.lean#L26) give equal service to corresponding names. The parameter-free policy for the operation-count bound is packaged in [sequential_uniform](OFT/UnknownCount.lean#L67).

**Upper analysis.** [L1](OFT/Recorded.lean#L52) records the actual waiting set at a push. [L2](OFT/Recorded.lean#L64) locates the last high segment. [L3](OFT/Recorded.lean#L94) bounds old service and the number of missed jobs. The main cost proof also maintains the offline-minus-online service difference on later jobs directly. [Capacity](OFT/Capacity.lean#L32) and [grouping](OFT/Group.lean#L39) combine the two cuts. The certified estimate variant uses [prefix masking](OFT/Trim.lean#L121) and [the same visible choice after masking](OFT/Estimate.lean#L108).

**Randomized lower analysis.** [Ratios](OFT/Ratio.lean#L23) take expected costs before suprema. [Finite expected cost](OFT/Attempts.lean#L69) gives almost sure completion and real integrability on an individual input. [The public plan](OFT/Menu.lean#L37) admits a policy specialized to that plan. [Coupling](OFT/Model.lean#L140), [online area](OFT/Online.lean#L41), [offline area](OFT/Offline.lean#L94) and [finite parameters](OFT/Margins.lean#L49) give a fixed input with a strict gap for every smaller proposed constant. [The transfer](OFT/Transfer.lean#L59) applies this obstruction to the original policy class.

**Exact cases and pairs.** The [waiting identity](OFT/Waiting.lean#L109) and [FIFO comparison](OFT/FIFOCharge.lean#L49) are proved by integration. [Virtual SRPT](OFT/Virtual.lean#L103) compares residual sums at the original release times. For the deterministic obstruction, [L4](OFT/LemmaFour.lean#L113) treats real margins. [The numerical test](OFT/Rules.lean#L62), [finite induction](OFT/Concatenate.lean#L143) and [cost comparison](OFT/PairCost.lean#L76) use the same input. The [strict violation of two](OFT/KnownCount.lean#L46) is finite.

## Supplementary replay

After a build, `lake env leanchecker -v OFT` replays the project modules against imported environments. The [declaration list](explicit.txt) also specifies the roots for a closed export. With the corresponding Lean tools available, the following commands regenerate the export and check it. The local export can exceed 200 MB. Its bytes can depend on the exporter and environment.

~~~sh
lake env leanexport OFT -- $(cat explicit.txt) > OFT.ndjson
lake env leanchecker --from-export OFT.ndjson
lake env lean4lean --import OFT.ndjson
~~~

The external checks share the Lean export path. Their scope and the independent reader's source replay are recorded separately in [verification](../verification.md).
