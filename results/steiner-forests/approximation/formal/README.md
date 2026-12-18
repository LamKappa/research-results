# Lean project

The entry point [Candidate.lean](Candidate.lean) imports the program guarantees, storage theorem and project root. The [paper correspondence](../verification/theorems.md) lists the relevant declarations. This directory contains 1,227 local Lean modules, the pinned toolchain, Lake configuration and manifest. This note is outside the Lean input digest.

## Read the statements

1. [Entry.lean](RP/SF85/Entry.lean) defines the original graph and its indexed inputs. [Support.lean](RP/SF85/Support.lean) handles sparse vertex identifiers. Use the [Sparse](RP/SF85/Sparse.lean) entry points for the results. The graph word in [SupplyGraph.lean](RP/Tempo/SupplyGraph.lean) carries the positive denominator itself.
2. [Run.lean](RP/SF85/Run.lean) makes the preliminary choices for the output, LP and sample. [GeneralGraph.lean](RP/SF85/GeneralGraph.lean) binds the comparisons to the produced order lists. [WrittenLP.lean](RP/SF85/WrittenLP.lean) builds the actual rows on the full branch. [QuickRows.lean](RP/SF85/QuickRows.lean) supplies the other branch.
3. [Whole.lean](RP/Tempo/Whole.lean) gives the output property and the individual binary programs. [SyncFinal.lean](RP/Tempo/SyncFinal.lean) supplies the joint run, sampling, and separate LP-stream printing. The actual cost quantifiers are in [SyncBoth.lean](RP/Tempo/SyncBoth.lean). [Envelope.lean](RP/SF85/Envelope.lean) bounds the LP code length.

Old section numbers in code comments are historical. Use the declaration names and the index above for the section numbering of this paper.

## Rebuild

Use Lean 4.35.0 and the revisions in [lake-manifest.json](lake-manifest.json). In particular, mathlib is pinned at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The package does not include the public dependencies or any compiled project objects. Prepare those dependencies at the listed revisions before an offline run. A normal Lake build in a fresh working copy with public dependency access can first provision them. Keep the checked manifest unchanged.

For the project alone, in this directory run

```sh
LEAN_NUM_THREADS=1 lake --no-cache --wfail build Candidate
lake --no-cache env lean Candidate.lean
```

For the archived-input and axiom checks use the [instructions](../verification.md) from the directory containing the paper. Rebuilding after restoring old project objects is an incremental check. For a clean comparison, use a fresh extraction with no local build directory and only the pinned public dependencies. The source proof uses the standard Lean axioms listed in the evidence page. Some definitions are noncomputable at the Lean language level. The machine-time statement is proved for the explicitly specified programs, independently of any direct Lean evaluator.
