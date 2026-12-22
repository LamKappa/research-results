# Lean project for the 1.67835 bound

**steiner-forests/approximation · v3 · AI research candidate**

[Candidate.lean](Candidate.lean) imports [the joint results](RP/SF167/Complete.lean) and the shared research library. It queries the transitive axioms of the declarations listed in the [index](../verification/declarations.json). The [statement map](../verification/theorems.md) points to individual proof locations. The [main input digest](../verification/inputs.json) covers the 1,372 modules reachable from that entry plus the build configuration, toolchain selector and dependency manifest. The [edition digest](../verification/edition.json) also includes [PaperLinks.lean](RP/SF167/PaperLinks.lean), a separate entry with four further proofs. This README is outside both digests.

## Read the result

* Start with [the mathematical statement](RP/SF167/Ratio.lean#L9) and [its proof](RP/SF167/Ratio.lean#L30). The two inputs in [Entry](RP/SF167/Entry.lean#L20) are indexed lists. The [walk correspondence](RP/SF167/Support.lean#L54) retains the semantics of original edges when unused ambient vertex identifiers are dropped. The [input word](RP/SF167/TimeSupplyGraph.lean#L60) carries the positive denominator itself.
* [Sparse](RP/SF167/Sparse.lean#L10) defines the deterministic result, the sample, the bit count and the LP. [The integer lift](RP/SF167/Sparse.lean#L39) keeps each original coordinate. [WrittenLP](RP/SF167/WrittenLP.lean) and [QuickRows](RP/SF167/QuickRows.lean) describe the long branch and the preliminary exits. [All seeds](RP/SF167/SyncCoins.lean#L50) identifies the entire integer interval with fixed-length Boolean lists.
* [GeneralGraph](RP/SF167/GeneralGraph.lean#L18) supplies the real market, using [one common refund](RP/SF167/AutomaticRefund.lean#L60), [simultaneous pricing](RP/SF167/MixedLedger.lean#L76) and the [checked tree data](RP/SF167/PriceTable.lean#L1492). Each leaf check uses kernel reduction. The [continuous extension](RP/SF167/Certificate.lean#L54) is proved for the exact rational domain. [The independent finite calculation](../verification/rates/README.md) is a cross-check. Its output is never passed to Lean as an axiom.
* For the time statement, read [the two charges on one trace](RP/SF167/SyncBoth.lean#L29), [the execution semantics](RP/SF167/SyncFinal.lean#L7) and [the joint program](RP/SF167/SyncFinal.lean#L60). [Theorem complete](RP/SF167/SyncFinal.lean#L71) also supplies the sampler and the stream writer. [Whole](RP/SF167/Complete.lean#L31) gives separate stack programs and [the quality statement](RP/SF167/InterfaceData.lean#L104) describes their mathematical outputs. See [the code for a delimited LP](RP/SF167/Wire.lean#L32), [row and term bounds](RP/SF167/Sparse.lean#L116) and [the bit count of the printed LP](RP/SF167/Envelope.lean#L84).

## Two additional proof combinations

[PaperLinks](RP/SF167/PaperLinks.lean) imports two modules already used by `Candidate`. The [four declarations](../verification/bridges.json) combine the proof steps for two lemmas from the paper. The original program and tables do not import this file.

* For Lemma 2, [one slot](RP/SF167/PaperLinks.lean#L171) uses only the refund cap and the residual cost bound. [Summing the slots](RP/SF167/PaperLinks.lean#L191) gives the estimator without assuming the final inequalities at the node.
* For Lemma 21, [one tree](RP/SF167/PaperLinks.lean#L17) gives masks supported on the chosen names of the owner. [The final construction](RP/SF167/PaperLinks.lean#L104) bounds the number of these masks by three and applies the double-crossing condition to that same choice.

## Rebuild

Use [Lean 4.35.0](lean-toolchain) with the [pinned packages](lake-manifest.json), including mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. The package contains no compiler objects or public dependency trees. In an offline installation prepare the public packages at their listed revisions first. Use a new extraction with no project objects for a clean check. Keep the supplied manifest unchanged.

Run these commands from this directory with Python 3.11 or later and the pinned Lean and Lake on the search path.

~~~sh
python3 -BI ../verification/bounded_build.py . --width 2
LEAN_NUM_THREADS=1 lake --no-cache --wfail build +Candidate +RP.SF167.PaperLinks
LEAN_NUM_THREADS=1 lake --no-cache env lean Candidate.lean
LEAN_NUM_THREADS=1 lake --no-cache env lean RP/SF167/PaperLinks.lean
~~~

The first command schedules dependency chains in batches so that hundreds of reduction-heavy modules do not start together. It invokes Lake throughout. The second command checks both entry points and can reuse the modules just built. The last two commands produce the unabridged axiom answers. The paper counts the 9,420 queries from the main entry. The four later combinations are recorded separately. For the inventory check, independent arithmetic, export and kernel replays see [reproduction](../verification.md#reproduction).

The mathematical definitions include noncomputable choices. The programs in the time proof are given by a formal syntax with a specified evaluation relation. The proof constructs witnesses for the same outputs, including the maximum closure tie choice and the short list of cycle masks. This project supplies the proofs and the numerical verifier. It contains no command-line solver for the full recursion.
