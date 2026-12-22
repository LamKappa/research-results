# Formal exchange theorem

The entry [Exchange.complete](RP/Exchange/Subcubic.lean#L72) quantifies over every real positive accuracy parameter, fixes integers for the entire family, then gives examples above every positive order threshold. Inspect the four records [Physical](RP/Exchange/Physical.lean), [Metric](RP/Exchange/Sequences.lean), [TrialResult](RP/Exchange/Uniform.lean) and [Subcubic](RP/Exchange/Subcubic.lean). The [statement index](../verification/theorems.md) includes the subsidiary lemmas.

The finite graph interface is in [Graph.lean](Research/Graph.lean). Masks are Boolean tests on physical edge IDs. The original vertices, edges, demands and arbitrary-support representation are in [Shape.lean](RP/Exchange/Shape.lean). The [joint query file](Candidate.lean) imports the entire dependency graph and requests the transitive axioms of each named theorem or lemma in the supplied sources.

## Build

Use Lean 4.35.0 with the exact public dependencies in [lake-manifest.json](lake-manifest.json), including mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The package includes 33 Lean sources, the [toolchain selector](lean-toolchain), [Lake configuration](lakefile.toml) and manifest. It omits compiled objects and dependencies. In a fresh directory, make the locked dependencies available to Lake. A first build with access to the public repositories can provision them. Keep the manifest unchanged.

```sh
LEAN_NUM_THREADS=1 lake --no-cache --wfail build Candidate
lake --no-cache env lean Candidate.lean
```

A clean project replay starts with no compiled local project objects. The compiled public dependency cache may be shared. See [verification](../verification.md) for the pinned input set and commands to compare the results. Counting in Lean is exact. No instance generator, sampler or optimizer is executed to prove the existence assertion.
