# Rebuilding the joint theorem

[Theorem and corollaries](RP/SF165LP/Result.lean) · [Input and output contracts](RP/SF165LP/Quality.lean) · [Top-level checks](Journal.lean) · [Proof correspondence](../verification/theorems.md) · [Audit summary](../verification.md)

The [joint statement](../paper.pdf#page=4) connects the returned edge indices to the sparse linear program. It gives a program for the joint output. [Appendix F.6](../paper.pdf#page=109) and [write_matrix](RP/SF165LP/Result.lean#L60-L67) also give a separate matrix writer with unique decoding at fixed dimensions. The original forest-only entry point [Candidate.lean](Candidate.lean) is unchanged.

## Prerequisites

Use [Lean 4.35.0](lean-toolchain), compiler commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, and the nine packages in [lake-manifest.json](lake-manifest.json), including mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The verifier expects clean checkouts at the pinned commits under `.lake/packages/`. Install the toolchain and supply these dependencies with your normal Lean setup before building. The driver checks each package revision with Git and restricts its Git subprocesses to local files. It has no dependency installation step. Use a dedicated copy. Keep your own artifacts out of the source directories.

## Commands

From the [release root](../README.md), use Python 3.10 or later. The first command checks hashes and import order without Lean. The second needs Git, Lean and Lake on the command path and the required dependencies installed. It builds the two proof targets and checks their statements.

~~~sh
python3 -BI verify.py --plan --width 1
python3 -BI verify.py --build --audit --width 1
~~~

A complete build is large. The width bounds how many module targets the driver requests in each stage. One target can pull in many prerequisites. The final checks load all required declarations. With existing matching objects, `python3 -BI verify.py --audit` checks the main theorem entries, downstream tests, exact types and axioms. `python3 -BI verify.py --all` also traverses the dependency records and rechecks the earlier declaration inventory. It does not request a full build unless you add `--build`. The [standalone numerical replay](../numbers/README.md) is available separately.

For an installation with previously built, matching dependencies and sufficient resources, the corresponding direct checks from this directory are

~~~sh
lake --no-cache --wfail build +Candidate
lake --no-cache --wfail build +RP.SF165LP.Termination
lake --no-cache --wfail lean Journal.lean
lake --no-cache --wfail lean Audit/SpecReview.lean
lake --no-cache --wfail lean Audit/BoundaryReview.lean
~~~

These direct commands do not perform the inventory, axiom and dependency comparisons of the driver. Use the bounded driver for a first build. The unmodified default target covers the integer version only. Use the additional target for the LP. No compiled proof objects, dependency checkouts, solver binaries or workspace logs are distributed.

For the exact import plan see the [base inventory](../verification/main.json), [extension order](../verification/lp/order.json) and [all source and configuration inputs](../verification/inputs.json). The historical checks used two incremental builds over previously checked copies of the base. See the [evidence record](../verification/lp/replay.json) for these scopes and the [verification guide](../verification.md) for their limits. An independent fresh build can take considerable time and memory.

Section and equation numbers in some proof comments predate this edition. Use the [statement map](../verification/theorems.md) to locate the current text. In particular, the [comment in Pooling.lean](RP/SF165LP/Pooling.lean#L4) refers to the argument in [Section 6.1.2](../paper.pdf#page=32) and [Lemma 6.2](../paper.pdf#page=33) and its use in [Section 3.3](../paper.pdf#page=13). The [clock check](Audit/Decimal.lean#L67-L81) concerns [inequality (3.8)](../paper.tex#L958-L962).

## What to inspect

1. [Base](RP/SF165LP/Base.lean) gives the recursive mathematical conditions. [Inputs](RP/SF165LP/Inputs.lean) fixes the actual order book and the weighted mean of trial charges. The stop field in the LP book is empty.
2. [Common comparison](RP/SF165LP/Certified.lean) uses one minimal completion and one allocation. [Orders](RP/SF165LP/Orders.lean) matches the real purchases. [Layers](RP/SF165LP/Layers.lean) applies the decision bound directly to fractional budgets.
3. [Matrix definitions](RP/SF165LP/MatrixDefs.lean) and [equivalence](RP/SF165LP/Matrix.lean) give the explicit LP. [Sparsification](RP/SF165LP/SparSystem.lean) preserves feasibility and objective on each assignment. [Finite coordinates](RP/SF165LP/SparColumns.lean) limit the mathematical variables to the columns present in the sparse matrix.
4. [Real assignments](RP/SF165LP/RealProjection.lean) and [rational minima](RP/SF165LP/Real.lean) justify the passage beyond rational candidates. [Output](RP/SF165LP/Output.lean) accounts for the original list and pruning.
5. [Printing](RP/SF165LP/Print.lean) and [all executions](RP/SF165LP/Termination.lean) concern the same functions as the main cost bound. [Specification review](Audit/SpecReview.lean) and [boundary review](Audit/BoundaryReview.lean) are independent downstream assertions and are not premises of the solver.
