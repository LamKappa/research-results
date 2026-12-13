# Lean guide for the two budget problems

**steiner-forests/paper · v2 · AI research candidate**

Start with [Steiner.lean](Steiner.lean). The scope is the four main statements of the [v1 manuscript](../paper.pdf), including the two asymptotic time guarantees. Names below are relative to `KSum`.

| Paper | Lean statement | What to inspect |
| --- | --- | --- |
| K1, pp. 1 and 5–9 | `Paper.K1`, `Paper.K1_original` | [ComponentAnswer](Steiner.lean) reads the actual forest and the chain dual from one output. The original-input theorem constructs the representation for arbitrary vertex and edge numberings. |
| K2, pp. 1 and 9 | [`k2`](KSum.lean) | [Full LP](KSum/Relaxation.lean), [gap proof](KSum/Gap.lean) and [physical optimum](KSum/Output.lean). Both minima are attained on feasible instances, including when they vanish. |
| F1, pp. 1 and 12–14 | `Paper.F1`, `Paper.F1_original` | [Represents.Solved and Solution](Steiner/SiteFormat.lean) cover rejection, distinct physical edge IDs, distinct open sites, reachability, a hard count and total price relative to every single optimum. |
| F2, pp. 2 and 10–12 | [`Balanced.F2`](Steiner/Balance.lean) | `Instance` allows parallel copies and blue edges at the root. `Grouping` partitions the prescribed blocks, all inserted edges and all removed edges. Each exchange is with the original tree. |

## Replay

In this directory, use [Lean 4.35.0](lean-toolchain) with the [committed Lake manifest](lake-manifest.json). The Mathlib revision is `56a005855ea17e0b0958f73ec801ae140b0a1679`. The build uses the nine public dependency revisions in that manifest. The first build requires those packages and their build artifacts or a way to build them. Start with a clean project build directory and run

```sh
lake --wfail build Steiner
```

The two root modules print axiom dependencies. Inspect the [verification record](../verification.md) for the checked files and independent replay scope.

## Which problem does each output solve?

**K1.** [Wire](KSum/Tape.lean) writes one rejection bit or a success bit followed by purchased edge IDs, a rational dual value and weighted label vectors aligned with the terminal list. [Readback](KSum/Readback.lean) reconstructs the partitions and recomputes the value. Repeated encodings can be summed and zero rows discarded without increasing the number of positive rows. The bound is on the cost of the delivered edges. [Partition](KSum/Partition.lean) also relates this optimum to the sum of independently priced Steiner trees. No optimization call on the returned groups is required. The chain is feasible for all columns, even those beyond the search height.

**F1.** [SiteSolver](Steiner/SiteSolver.lean) tries feasible counts of red witnesses. The count is fixed within each branch. Two red witnesses may name the same site. The branch comparison charges both opening occurrences and counts a shared physical edge once. Decoding removes duplicate site and edge IDs. Across branches the solver compares the actual decoded bills. Every client reaches an open site, including via a path of length zero. The output is the purchased network and the open sites. It need not list each path or remove every physical cycle. The opening coefficient one applies to the comparison of the total price. It gives no separate bound on the opening bill alone.

## How execution enters the proof

For both results, the same word occurs in `Turing.Runs` and the mathematical output predicate. Each statement quantifies the program before the instance. K1 also quantifies it before the precision. For F1 the program and exponent can depend on the fixed precision.

1. [Serialization](Steiner/Serialization.lean) accounts for reading the public graph and writing the answer. [Language](Steiner/Language.lean) defines `Fast` through a single finite source program for a family of inputs. Intermediate table bounds cover all iterations. [Sets](Steiner/Sets.lean) implements finite functions by key and value lists. Looking up a route and constructing a table both require computation.
2. [ComponentTime](Steiner/ComponentTime.lean) and [FacilityTime](Steiner/FacilityTime.lean) build the search procedures from these operations, including shortest paths, menu construction, all tested exchanges, selection, stopping and decoding. [ColorTables](Steiner/ColorTables.lean) bounds K1's precision-dependent enumeration separately.
3. [Control](Steiner/Control.lean) gives the finite instruction layout. [Instructions](Steiner/Instructions.lean) simulates the control and implements the operators, including the [binary arithmetic](Steiner/BitArithmetic.lean). [Stack](Steiner/Stack.lean) realizes every word operation on four bit stacks. The proofs account for copying, projection, memory access, tests and loop state. The integer annotations in the source language are intermediate bounds.
4. [Turing](Steiner/Turing.lean) simulates each stack instruction in at most two tape steps. A finite table selects one head and branches on blank, zero or one. A step can write one cell and move that head at most one position. The initial configuration contains the raw input alone. At halt the complete answer is on tape one and the other three tapes are blank. `Turing.Runs.execute` and `Turing.Runs.replay` connect the trace to execution and observation. The time bound never enters the transition table.

[Transfer](Steiner/Transfer.lean) combines these proofs. For $\varepsilon=a/b$ with $0<a\le b$, K1 takes at most

$$
2^{2^{(64+d)\lceil b/a\rceil}}(L+2)^d
$$

steps with one exponent $d$. Here $\lceil b/a\rceil=\lfloor(b-1)/a\rfloor+1\le 2/\varepsilon$. For F1 the bound is $(L+2)^d$ at each fixed precision. There is no claim that the resulting constants or transition tables are practical.

The bit length $L$ is the length of the legal numbered input. Unary headers count explicitly listed vertices and records. Endpoints, costs, the budget and both precision fields use self-delimiting binary integers. [`component_size` and `facility_size`](Steiner.lean) compare $L$ with the binary payload plus one unit per explicit vertex and record, with factors at most 6 and 8. The facility encoder writes zero placeholders at noncandidate vertices. A succinct input specifying exponentially many unlisted vertices is outside this convention.

## How the proofs differ from the manuscript

- **K1.** The search uses integer binning for color maps, admits repeated leaf labels, and charges physical edge IDs. Strict threshold tests at right endpoints and a finite sum over levels implement the refund. Different colors certify different components at a sampled threshold. Collisions can only lower this estimate. A map separating the comparison labels gives the required refund, and the table recovers a placement at no greater raw price. [Coloring](KSum/Coloring.lean), [Moves](KSum/Moves.lean) and [Truncation](KSum/Truncation.lean) prove the relevant comparisons.
- **K2.** The [direct proof](KSum/Gap.lean) uses a minimum-potential state for the existence of a dual certificate. The algorithms never receive such a state.
- **F1.** [RedMST](Steiner/RedMST.lean) starts with a common price adjustment favoring red edges and repeatedly makes a least-cost valid red-to-blue replacement. [ClientTrees](Steiner/ClientTrees.lean) and [GroupedSearch](Steiner/GroupedSearch.lean) supply comparison pieces and fresh witness IDs. The harmonic charge uses shared physical supports.
- **F2.** The [exchange proof](Steiner/Balance.lean) uses two integer vertex potentials. Each is constant on the edges already assigned to its side. Their sum is constant on the unassigned edges. Both vanish at the root. If both assignments of one edge created nonzero solutions, a linear combination would contradict the previous uniqueness. At the end, component indicators force connectivity. Contraction and lifting preserve the required reference to the original tree.
