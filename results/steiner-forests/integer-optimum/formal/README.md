# Rebuilding the proof

**AI research candidate · steiner-forests/integer-optimum/v1**

[Main declarations](Candidate.lean#L15) · [Execution](RP/SF165/App/Forest.lean#L11) · [Statement map](../verification/theorems.md) · [Audits and limitations](../verification.md)

The solver function is [`R65.App.concrete`](RP/SF165/App/Concrete.lean#L11). The theorem quantifies over one finite control program and a fixed exponent before all inputs. It proves existence and cost bounds for the program. The distribution contains no compiled solver.

## Source set

[Lean 4.35.0](lean-toolchain) is required, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. The [Lake project](lakefile.toml) uses mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. All nine package revisions are locked in [lake-manifest.json](lake-manifest.json).

| Inventory | Content |
| --- | --- |
| [Main inputs](../verification/main.json) | 2,470 reachable source modules by imports from `Candidate`, plus the toolchain, project file and dependency lock |
| [Full source set](../verification/inputs.json) | The main inputs plus six separately executed Lean inspections |
| [Comparison with the earlier proof](../verification/baseline.json) | Paths added, carried forward, replaced or left out of the main project |
| [Proof dependencies](../verification/scope.json) | Actual transitive dependencies of the four headline declarations, distinct from import reachability |

Use an independent, writable copy of the whole release. In particular, a directory containing just the files changed from the previous paper cannot reproduce the proof. All commands below start at the release root, one level above this directory.

## Check source and plan

With Python 3.10 or later the following commands use the standard library only.

~~~sh
python3 -BI verify.py
python3 -BI verify.py --plan --width 2
python3 -BI verify.py --numbers
~~~

The first command checks the computational inventories and the archived results. The second constructs and verifies a build order without compiling. The third recomputes the [price and clock evidence](../numbers/README.md). No step in this group requires Lean.

## Provision dependencies and rebuild

Install the pinned Lean toolchain and its Lake first. In `formal/.lake/packages/` provide clean Git checkouts named exactly as in the manifest, at each recorded revision. These are third-party dependencies. A local mirror or preprovisioned checkouts are suitable. The driver checks revision, tracked changes and extra Lean sources, refuses an override file and disables Git network transports for its subprocesses. Provision any required third-party build inputs in advance. Do not regenerate the lock or copy project build objects for a clean rebuild. Use an offline environment if strict network isolation is required.

~~~sh
python3 -BI verify.py --build --width 2
python3 -BI verify.py --all
~~~

The first command builds and finishes with `lake --no-cache --wfail build +Candidate`. The [bounded scheduler](../verification/bounded_build.py) submits a small number of dependency chains at a time and sets `LEAN_NUM_THREADS=1`. Width 2 gives 528 stages before the final target check. Use width 1 on a constrained machine. This is a substantial proof build. Keep its working files out of the source inventory. A failed batch can be investigated in the same build tree before rerunning the command.

The second command requires a successful build. It runs the six inspections and queries all 34,093 located public declarations. For a shorter pass use `python3 -BI verify.py --audit`, which runs the contract, trace and decimal checks and queries 130 selected declarations. Neither command requests a new project build. All three forms check the source set again at the end.

## Reading the inspections

* [C21Contract](Audit/C21Contract.lean) restates the specification over the raw lists and checks the types at the interface.
* [Traces](Audit/Traces.lean#L55) relates every completed run to a unique decodable answer and includes existence of a run. [Decimal](Audit/Decimal.lean#L69) proves the displayed interval and component budgets.
* [Inventory](Audit/Inventory.lean), [CopyBodies](Audit/CopyBodies.lean) and [Outer](Audit/Outer.lean) inspect project constants, repeated names and external dependencies. [The graph checker](../verification/full_graph.py) compares their union with the packaged closure and axiom data.

These checks consume the built project. None is imported by `Candidate`. The original independent build used its own scheduling and the same main sources. See [Verification](../verification.md) for exactly what was rebuilt and which artifacts were reused.
