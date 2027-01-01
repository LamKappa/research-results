# Verification of Online Flow Time with Finite Lists of Processing Times

**AI research candidate · online-flow-time/paper/v3 · 1 January 2027**

The statements retain their separate information and timing assumptions. No human proof review is claimed.

[Paper, version 2 (18 pages)](paper.pdf) · [TeX](paper.tex) · [Previous edition](https://github.com/LamKappa/research-results/blob/2c9f4ebb4fc14caafcefdf2778d861cd5fbc4fa9/results/online-flow-time/paper/README.md)

This revision changes the exposition only. The statements and arguments were compared with the preceding manuscript. The Lean sources, dependencies and computational evidence are unchanged. No new Lean build is claimed.

| Current file | SHA-256 |
| --- | --- |
| `paper.tex` | `b0099deaf094932cd65c95e0bea237c52000ea11bf52a9ffe510fd2863ee3598` |
| `paper.pdf` | `5060601df953164c8aadfc0d15f386a95efa7c4754656fbcea9336190a8066b4` |

The [statement table](paper.pdf#page=2) retains T1–T6 and L1–L4. The current theorems are [1.1](paper.tex#L161), [3.1](paper.tex#L470), [4.1](paper.tex#L753), [5.1](paper.tex#L919), [5.2](paper.tex#L956) and [5.3](paper.tex#L1019). The four lemmas are now [3.2](paper.tex#L517), [3.3](paper.tex#L564), [3.4](paper.tex#L620) and [A.1](paper.tex#L1064). The [model](paper.pdf#page=3) continues on [page 4](paper.pdf#page=4). The entry points for the proof projects are unchanged.

## Earlier verification record

The checks, dates, hashes and manuscript locations below refer to [the preceding edition](https://github.com/LamKappa/research-results/blob/2c9f4ebb4fc14caafcefdf2778d861cd5fbc4fa9/results/online-flow-time/paper/verification.md) or the earlier versions identified there. The new text retains the same mathematical claims.

**AI research candidate · Web edition `online-flow-time/paper/v2` · Paper and Lean proofs `online-flow-time/paper/v1` · 23 December 2026**

[Paper](https://github.com/LamKappa/research-results/blob/2c9f4ebb4fc14caafcefdf2778d861cd5fbc4fa9/results/online-flow-time/paper/paper.pdf) · [TeX](https://github.com/LamKappa/research-results/blob/2c9f4ebb4fc14caafcefdf2778d861cd5fbc4fa9/results/online-flow-time/paper/paper.tex) · [Formal statement map](formal/README.md) · [Source-side checks](formal/checks.json) · [Non-author replay](formal/reader-check.json)

This release concerns single-machine online total flow time under finite lists of processing times and under gradual revelation. The benchmark knows the true sizes, and randomized cost is evaluated on each fixed input. The checked Lean statements support the conclusions of the six theorems and four lemmas, with the proof variants below. The mathematical interpretation of the statements is a separate judgment by the originating AI and non-author AI readers. No human proof review is claimed.

## Identifying the checked version

| Object | SHA-256 |
|---|---|
| Release `paper.tex` | `4857d3451439104ddb1c79ef995c6d2c96dac66bfee13e72c11046ab6af16cec` |
| Release `paper.pdf` | `e2393d04a4afcee9b51d935970d40f8867cff383967e109d305d48977637a1c5` |
| Lean inputs, including the `formal/` prefix | `9c11c22b83e7be8b3fe3e619e8f8c55abab67b5f75446373d24f0a4980543007` |
| Lean inputs, relative to the project root | `9300a34c9359c92a1963ec11d53b7b54f0ea07bbfb6b64caa0b5a96efc38890f` |

Both Lean fingerprints cover 117 source files and three configuration files. The first hashes a UTF-8 JSON object of relative path to lowercase file digest, sorted keys, two-space indentation and a final line feed. The second hashes path-sorted lines consisting of the file digest, two spaces, the path relative to `formal/`, and a line feed. The proof guide, declaration list and review records are outside these two fingerprints.

## Manuscript and proof versions

The [source-side](formal/checks.json) and [non-author](formal/reader-check.json) proof records are preserved as issued. Their manuscript hashes identify the version used for the mathematical review. Its TeX hash was `8b3a527e825db08720fd53e551bacc92e49eb671439fc09c3c07f06d3c436cd4` and its PDF hash was `8eecee91b28f4ddbc323689d7835cc3506e7243784641cd7fdc0171d76b9417a`. Those records document the checks performed at that time. [Rights and reuse](LICENSE.md) gives the terms for this release.

The sole TeX change for distribution was the reuse paragraph on page 16. All mathematical text, theorem and lemma locations, and 120 proof and build inputs are unchanged. A separate non-author AI reader rebuilt the release PDF from the single TeX file in an empty directory. It matched the release hash above. Both checks found identical renderings of pages 1–15 relative to the reviewed manuscript. The final page retains the disclosure, proof pointers, layout credit and seven references. We reused the existing Lean replay after comparing its inputs byte for byte.

## Review and replay

- **Originating project.** We checked the full argument, from the physical model and information transfers through the flow and optimal-ratio inequalities. The formal development includes the offline optimum. No scheduling simulation or finite search result is a proof premise.
- **Additional AI readers.** Readers examined the paper and the relevant Lean sources. A review found a defect in an earlier definition that allowed an unannounced job count to affect tie choices. Tests exhibited both an idle policy and a completing policy with that defect. Matching external histories across different finite label types excludes both. The revised proof uses one rule on visible IDs.
- **Non-author proof replay.** A reviewer who had not derived the results or written the proof project first recorded the paper's obligations. The reviewer independently recomputed both fingerprints, rebuilt the 116 project modules and ran [Verify.lean](formal/Verify.lean). Both project builds started with empty output and no inherited `LEAN_PATH`. They shared the host, toolchain and compiled third-party dependencies. All nine dependency checkouts were compared with the lock. This reviewer also reproduced the mathematical review PDF and checked its rendered pages.
- **Assumptions.** The non-author environment scan and the source-side checks agree on all 1,248 explicit declarations, including 871 theorems and lemmas. Their transitive axiom sets contain only `propext`, `Classical.choice` and `Quot.sound` or subsets thereof. The reviewer counted two repeated generated equation names separately from explicit declarations. No placeholder proof or native evaluation oracle enters the results.
- **Supplementary kernel checks.** The originating project ran `leanchecker` on all 116 modules and exported all [explicit names](formal/explicit.txt) with their transitive dependencies using Lean export format 3.1.0. The default kernel, `leanchecker-paranoid` and `lean4lean` accepted this export. The last tool reported 37,245 declarations. Its bundled executable could not read these compiled object headers directly, so it used its text import path. All three tools rejected a separate small control in which a theorem's proof was replaced by an expression of the wrong type. These checks share one exporter and one interpretation of the statements. They do not give independent evidence about how the model was chosen.
- **Limits.** The checks rely on software and hardware, including the shared library objects. Third-party dependencies were not rebuilt from source. The paper has no implementation-time or memory guarantee. AI checks can share blind spots. No human or peer review, venue acceptance or priority is claimed.

## Scope by claim

| Paper | Formal scope and differences |
|---|---|
| [T1, pp. 1–3](https://github.com/LamKappa/research-results/blob/2c9f4ebb4fc14caafcefdf2778d861cd5fbc4fa9/results/online-flow-time/paper/paper.pdf#page=1) | [OFT.T1](formal/OFT/Main.lean#L45) includes ordinary and announced common lists. The [single witness](formal/OFT/Comparisons.lean#L44) precedes both parameters. [Integer witnesses](formal/OFT/Witness.lean#L105) depend on the proposed smaller factor for arbitrary real caps. The nondegenerate real witness uses all entries and the full span. The [singleton endpoint](formal/OFT/Rising.lean#L67) has exact ratio one. |
| [T2 and L1–L3, pp. 5–8](https://github.com/LamKappa/research-results/blob/2c9f4ebb4fc14caafcefdf2778d861cd5fbc4fa9/results/online-flow-time/paper/paper.pdf#page=5) | [OFT.T2](formal/OFT/Sequential.lean#L27) covers every observation time. [Explicit traces](formal/OFT/Recorded.lean#L52) retain the waiting set at a push, the last high segment and both cut exceptions. The cost proof maintains a service difference directly. It uses tags only for analysis. The [ESA slot result](formal/OFT/Visible.lean#L83) supplies no estimate or list and never gives the rule the operation cap. |
| [T3, pp. 9–11](https://github.com/LamKappa/research-results/blob/2c9f4ebb4fc14caafcefdf2778d861cd5fbc4fa9/results/online-flow-time/paper/paper.pdf#page=9) | [OFT.T3](formal/OFT/Families.lean#L62) permits an infinite family supremum. The proof rounds the start of the later arrivals upward in both time models and pays at most one unit of work for rounding. It chooses finite parameters for each strictly smaller factor. The [disjoint class](formal/OFT/Families.lean#L75) uses real time. An integer conversion may rescale the base list separately for each witness. |
| [T4, p. 11](https://github.com/LamKappa/research-results/blob/2c9f4ebb4fc14caafcefdf2778d861cd5fbc4fa9/results/online-flow-time/paper/paper.pdf#page=11) | The [estimate](formal/OFT/T4.lean#L39) can fall inside an operation, on its boundary or at completion. Its shared value can vary across instances. The [no-estimate case](formal/OFT/StepLower.lean#L73) is a different policy class. Completion reports imply consistent operation disclosures on compatible prefixes. |
| [T5, p. 12](https://github.com/LamKappa/research-results/blob/2c9f4ebb4fc14caafcefdf2778d861cd5fbc4fa9/results/online-flow-time/paper/paper.pdf#page=12) | [Equation (14)](formal/OFT/Waiting.lean#L109) follows by integration on the actual service intervals. The [virtual comparison](formal/OFT/Virtual.lean#L103) uses residual-sum dominance and keeps original releases. [Exact shared pairs](formal/OFT/T5.lean#L97) and [disjoint scalings](formal/OFT/T5.lean#L82) have distinct quantifiers. |
| [T6 and L4, pp. 12–15](https://github.com/LamKappa/research-results/blob/2c9f4ebb4fc14caafcefdf2778d861cd5fbc4fa9/results/online-flow-time/paper/paper.pdf#page=12) | [The real-parameter lemma](formal/OFT/LemmaFour.lean#L113) includes the old-job offline promises. The concrete construction also exhibits its own disjoint offline windows. [OFT.T6](formal/OFT/KnownCount.lean#L65) permits the count and span bound in advance. The bad instance depends on the fixed deterministic policy. It gives neither a randomized lower bound of three nor an exact deterministic ratio. |

For completed runs, the ordinary queue integral and the slotted queue sum equal the real flow cost. A missing hit uses zero in the completion field and infinity in the [extended cost](formal/OFT/Attempts.lean#L49). The finite queue identities are not applied to that encoding. In the randomized lower bound, a finite guarantee implies integrability on each fixed input. The argument synchronizes only finitely many inputs on the tape space before extracting one bad input. The empty carrier, included for convenience in Lean, contributes zero to the worst-case ratio.

## Reproduction

See the [Lake instructions](formal/README.md#build) for Lean 4.35.0. To reproduce the manuscript in a fresh directory containing only `paper.tex`, run this command three times with TeX Live 2026.

~~~sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
~~~

Both figures are native TikZ. The release builds used pdfTeX 1.40.29 on the same host. Equivalent rendering on other installations need not imply identical PDF bytes. [Contributions](AI.md) and [licenses](LICENSE.md) apply to this version.
