# Steiner Tree in Lean

This source set accompanies [A 23/18-Approximation for Steiner Tree](../paper.pdf), an AI research candidate. It contains a 559-module main project and one separate extension, [Exterior.lean](Exterior.lean). Both use the same [toolchain](lean-toolchain), [Lake configuration](lakefile.toml) and [lock](lake-manifest.json). See [verification](../verification.md) for the two replay scopes and the combined source fingerprint.

## Build

Use Lean 4.35.0 and its matching Lake, with the locked external dependencies available. On a new machine Lake may need network access to obtain the public dependencies. Start in this directory with no project build or package overrides. Do not run a dependency update. The first command in the following pair selects the default target. The second checks the extra outside-leaf statement.

```sh
lake --no-cache --wfail build
lake --no-cache env lean -DwarningAsError=true -o Exterior.olean Exterior.lean
```

For a first build with limited parallelism, use the following **instead**. Read [order.txt](order.txt) first. It contains 127 build commands on module groups in dependency order followed by the default build. Limiting Lean threads alone need not limit all concurrent Lake tasks. The large batch groups in this file request at most two certificate modules at once.

```sh
export LEAN_NUM_THREADS=1
sh -e order.txt
lake --no-cache env lean -DwarningAsError=true -o Exterior.olean Exterior.lean
```

Both recipes require the final command. The output file belongs to the build, outside the versioned input list. A no-cache option alone does not remove prior project outputs. A cold project check needs a fresh copy including the sources and configuration but no inherited project compilation products. The default build prints 21 named axiom dependencies. The extra command prints four more. The main entry is an existence proof for a finite machine. No practical graph solver is extracted.

## Follow the output

1. [Target](DD/Target.lean#L44) defines the bit string for either a rejection or a list of distinct original edge IDs. [Physical](DD/Physical.lean#L51) compares to a least price over all feasible edge sets and rules out extra components.
2. [Finish](DD/Finish.lean#L37) uses the same output word in the time and price arguments. [Candidate](Candidate.lean#L13) fixes the scale count, states the result for that exact word and transfers it to arbitrary finite names.
3. [Scale](DD/Scale/Algorithm.lean#L45) takes the cheapest restored offset. [Column](DD/Scale/Column.lean#L63) binds the local purchases to one feasible comparison. [Solver](DD/LLP/Solver.lean#L43) repairs an approximate minimizer. [Time](DD/Time/Overall.lean) includes the sparse input, rational calculation, paths and output. [The four-tape simulation](Steiner/Turing.lean) accounts for actual finite-control steps.
4. [Group](DD/Group.lean) and [Window](DD/Window.lean#L8) supply the tree comparison. The integral for the actual minimum cost is explicit in [Minimum](DD/Minimum.lean#L28). [Core](DD/Core.lean#L22) and [FixedVector](DD/FixedVector.lean#L13) give separate consequences for a supplied real vector. [Outside](Exterior.lean#L447) allows a new label with only unit coverage.

## Follow a certificate

- Begin with [the real target](DD/Tile/Bridge.lean) and [its row expressions](DD/Tile/Value.lean). [Roles](DD/Tile/Roles.lean) enumerates the tasks. [Range](DD/Tile/Range.lean) shows that actual layouts occur in the enumeration. [Place](DD/Tile/Place.lean) supplies weights for the piecewise linear prices of the parent and children. The guard and interpolation proofs connect the exact formulas to homogeneous rows.
- For the first task see [the start of Batch000](DD/Fan/Batch000.lean#L9). The entries are a twig, a cherry, a high parent, state zero, and default direction. The list of tasks has a parallel list of proof trees. A split enables the rows for one branch at a time. A leaf is an integer scale and a stream of nonnegative coefficients with row numbers. [Stream](DD/Tile/Stream.lean#L138) proves soundness of the packed comparisons. [Finite](DD/Tile/Finite.lean) turns an accepted object into a real inequality.
- [End](DD/Fan/End.lean#L185) proves that all ordered lists together cover the required pool. [Nominal](DD/Nominal.lean) discharges the remaining geometric hypothesis. [One twig](DD/Weave/Paid.lean#L87) and [two internal children](DD/Weave/Blanket.lean#L48) link these real inequalities to actual lengths. [Ten positions](DD/Block/Ten.lean#L13) and [the induction](DD/Block/Settle.lean#L49) handle arbitrary depths.

The 176 batch sources contain 125,005,392 bytes. They are the proof payload for the finite step. One can inspect the formulas and run the [unpacked checker](../check_certificate.py) without reading all the numeral streams. The checker is outside the Lean dependency graph. Some comments in the Lean files retain earlier derivation labels. For the numbering in this edition use the [statement map](../verification.md#statement-map).

The [notices](../NOTICE.txt) distinguish unchanged library files from adaptations. No forest approximation factor or precomputed LP solver output is a hypothesis.
