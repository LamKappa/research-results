# Optimal Rules for Online Bin Packing with Dispatch Deadlines

**AI research candidate · online-bin-packing/dispatch-deadlines/v6 · Manuscript version 3 · 1 January 2027**

In Online Bin Packing with Dispatch Deadlines (OBP-DD), First-Fit attains the optimal deterministic competitive ratio **16/7**. The same optimum holds for the absolute and asymptotic ratios. Version 2 introduced a **parametric analysis for bounded item sizes**, with a sharp result for every size cap.

This revision changes the exposition only. The [previous text](https://github.com/LamKappa/research-results/blob/9faec16e666f560c375e0f5a47dd87b61df2a8cc/results/online-bin-packing/dispatch-deadlines/paper.pdf) and the [verification record](verification.md) distinguish the manuscript and evidence versions.

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Seven theorems and Lemma 5.2 in Lean](formal/Candidate/Dispatch.lean) · [Build instructions](verification.md#reproduction) · [Verification record](verification.md)

**[AI research path](research/route.md) (v5).** That account traces the early drafts, the choice of placement rules, the size cap and the Lean review. That web edition kept version 2 of the manuscript and the v4 dispatch proofs. The new text and diagram use [CC BY 4.0](licenses/CC-BY-4.0.txt).

**Lean evidence update (v4).** The earlier 19-page paper and its original Lean library are v2. [The v3 web revision](https://github.com/LamKappa/research-results/tree/f62dcdb1c6a23243b212cbc7bdf11e0bcf4ca881/results/online-bin-packing/dispatch-deadlines) fixed the web display of the parameter formula. Version 4 formalizes the correspondence between dated dispatches and permanent bin records. Each theorem has a direct Lean statement. That update preserved the paper and the original proof files.

The [dated model](formal/Candidate/Dispatch/Model.lean) includes voluntary departures. Between arrivals the rule may send a bin before its earliest deadline. At the next arrival a bin that has already left is unavailable, even if its original deadlines would allow reuse. The v4 proofs derive legal placements on live bins, preserve the number of bins used and identify the same offline optimum. See the [dispatch proofs](verification.md#dispatch-and-causality) and the [original entry](formal/Candidate.lean).

## What changes when all items are small?

Fix a real cap $0<\eta\le 1$ and require every size to be at most $\eta$. Put $r=\max(2,\lfloor 1/\eta\rfloor)$. The optimal factor for both measures is

$$R_\eta=2+\frac{r}{r^2+r+1}.$$

First-Fit achieves this without using the cap. A competing rule may know the cap and need only be legal on inputs respecting it. For every such deterministic rule, every $p<R_\eta$, every real $C$ and every natural $m$, there is a fixed finite input with $\mathrm{OPT}\ge m$ and cost greater than $p \mathrm{OPT}+C$.

| Cap on every item | Both optimal ratios |
| --- | --- |
| $1/3<\eta\le1$ | $16/7$ |
| $1/4<\eta\le1/3$ | $29/13$ |
| $1/5<\eta\le1/4$ | $46/21$ |
| $1/(r+1)<\eta\le1/r$, integer $r\ge3$ | $2+r/(r^2+r+1)$ |

At $\eta=1/3$ the optimum is **29/13**. Theorem 5.1 concerns a different question. It permits larger items, but requires the rule to use First-Fit on items up to a threshold. A rule using three priority classes based on bin minima also attains 16/7 on unrestricted inputs, with arbitrary deterministic ties. Earliest-Fit has ratio 7/3.

**Best-Fit credit.** A contributor recalls that Chiang, Hon, Iwama and Yang announced the tight value **27/10** during the ISAAC 2026 Best Paper Award Presentation. The [official program](https://www.algo-door.com/isaac2026/program.html) identifies the talk, authors and time. It does not document the numerical claim. With the value known, this project derived a self-contained proof and verified it in Lean. We claim neither priority for the value nor a difference from the speakers' proof. Theorem 6 establishes both the absolute and asymptotic ratios for our stated tie-break. The recollection concerns the numerical value alone.

## Model and results

Online and offline bins have unit capacity. Each item reveals its real arrival time, size in (0,1] and real dispatch deadline on arrival. Its deadline may equal its arrival time. Assignment is immediate and irrevocable. All arrivals at a given time are processed in input order before dispatches. Each bin leaves by its earliest deadline. The objective counts bins used against a clairvoyant offline optimum. Input length is unknown.

Each general deterministic lower bound allows a fresh bin even when reuse is possible, and permits voluntary early dispatch. The formal model keeps records of all used bins. A rule can skip a record it has already dispatched. Conversely, dispatching at the current earliest deadline realizes any allowed assignment sequence. The Any-Fit rules below reuse a feasible bin whenever possible and keep bins until due.

For a fixed comparison of two feasible bins using the arriving size, the bins' size multisets and their relative opening order, require an actual Any-Fit algorithm that always chooses the pairwise winner. In this class optimality has a test involving **ordinary packing alone**. Whenever the minimum sizes of the k bins sum to at most one, their combined load must be at least 7(k−1)/9. The premise means that one item from each bin can share an offline dispatch when the items arrive together. Any violation of the load condition can be turned into a strict asymptotic gap by supplying tiny items to the offline packing.

| Claim suffix | Result | Paper |
| --- | --- | --- |
| #opt | General lower bound allowing voluntary openings and early dispatch. The First-Fit bound is known. | Theorem 2.1, pp. 4, 7–10 |
| #test | Necessary and sufficient bin-minimum condition for realizable fixed pairwise comparisons. | Theorem 3.1, pp. 5–6 |
| #cutoff | Requiring First-Fit only through size θ guarantees optimality for the whole class exactly when θ ≥ 1/3. | Theorem 5.1, pp. 10–11 |
| #classes | Cutoffs 2/9 and 1/3 suffice. No one cutoff guarantees optimality for every tie-break. | Theorem 5.3, pp. 12, 16 |
| #ef | Earliest-Fit minimizes the existing deadline before placement, with arbitrary ties. | Theorem 6.1, p. 13 |
| #bf | Best-Fit maximizes existing load, with the oldest bin first on ties. | Theorem 7.1, pp. 14, 17–18 |
| #parametric | First-Fit attains the exact optimum for every cap. The size promise holds throughout the input. | Theorem 8.1, pp. 15, 19–20 |

The test has no generality claim for arbitrary history- or deadline-dependent priorities. Sections 5 and 6 use separate arguments for choices outside that test. The bounds concern bin counts. No randomized ratio or implementation time bound is claimed.

## Context and credit

Chiang, Hon, Iwama and Yang, [ISAAC 2026](https://doi.org/10.4230/LIPIcs.ISAAC.2026.24) and [full version](https://arxiv.org/abs/2611.08792v1), proved a 16/7 lower bound for Any-Fit, the matching First-Fit result and an 11/5 general deterministic lower bound (Theorems 2, 4 and 5). We use their four-bin pattern, the load estimate in the proof of Claim 11 and the deadline bisection and grouping of first items from Section 5, Algorithm 2 and Lemma 12. Section 6 of the proceedings paper asked how to narrow the general gap and whether Best-Fit matches First-Fit. It left the Best-Fit value undetermined. The contributor recalls the announcement at the subsequent talk in Hangzhou on 9 December 2026, 11:00–11:30.

That talk inspired this project. The work draws extensively on the paper and may also reflect the presentation. The main advances relative to the written comparison are the general deterministic 16/7 lower bound, the bin-minimum criterion, the guarantees for families of priority rules and the exact parametric curve. The Best-Fit proof also uses classical weights and size ranges, credited in the manuscript.

Compared with [version 1](https://github.com/LamKappa/research-results/tree/81bd0bca0b816b0454ef6ddd2cf2f2448f24940d/results/online-bin-packing/dispatch-deadlines), the first six claim suffixes are unchanged. The numbering now follows the sections. Section 8 and Appendix C give the parametric extension. Above 1/3 a finer grid enforces the cap in the original construction. At or below 1/3 a second load estimate for First-Fit and an adversary that can stop inside any block give matching bounds. Figure 2 shows the jumps.

We checked the proceedings, the full version and public title and definition searches on 14 December 2026. This comparison is limited to the model above. Ordinary parametric bin packing lacks dispatch deadlines. Dynamic bin packing with departing items, delay costs, and offline scheduling with known windows pose different questions. We make no priority claim.

## Reproduction

For the full evidence build, run `lake --no-cache --wfail build +Candidate.Dispatch` inside `formal/` with the locked dependencies. A bare `lake build` selects the original target. The [reproduction guide](verification.md#reproduction) includes both axiom audits and both kernel checks.

The [TeX source](paper.tex) is self-contained. Use pdfLaTeX with Latin Modern and the packages listed in the preamble. Compile in a clean directory until the references are stable. The resulting paper has 21 pages.

```sh
export SOURCE_DATE_EPOCH=1798766400 FORCE_SOURCE_DATE=1
for pass in 1 2 3; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex || exit 1
done
```

Lean requires the [pinned toolchain](formal/lean-toolchain) and [dependency lock](formal/lake-manifest.json). Follow the [verification procedure](verification.md).

## Tools and reuse

A contributor suggested deadline separation and the investigation of Earliest-Fit and opening order, and relayed the bounded-size conjecture and block construction. ChatGPT (GPT-6 Pro, as identified by the contributor) was used for the initial stock and Best-Fit arguments. Codex was used for the structural results, Earliest-Fit, the parametric arguments, proof revision, formalization, writing and AI checks. No human proof review or peer review is claimed. LamKappa serves solely as release maintainer.

Original text, LaTeX, figures, tables and documentation are licensed under [CC BY 4.0](licenses/CC-BY-4.0.txt). Original code, Lean files and project configuration are licensed under [Apache-2.0](licenses/Apache-2.0.txt). See the [rights map](LICENSE.md) for official terms, the adapted page design and third-party exceptions.

## Citation and reports

When using the additional dispatch proofs, also cite *Lean evidence for Optimal Rules for Online Bin Packing with Dispatch Deadlines*, 16 December 2026, `online-bin-packing/dispatch-deadlines/v4`. The v4 documentation and new Lean sources use the same CC BY 4.0 and Apache-2.0 terms, respectively.

*Optimal Rules for Online Bin Packing with Dispatch Deadlines*. AI-generated research manuscript, version 3, 1 January 2027. [GitHub online-bin-packing/dispatch-deadlines/v6](https://github.com/LamKappa/research-results/tree/online-bin-packing/dispatch-deadlines/v6/results/online-bin-packing/dispatch-deadlines). For a particular result, append its claim suffix. Cite the original sources for their results. When discussing the Best-Fit value, preserve the attribution to the reported announcement and distinguish it from this proof.

Report ordinary mathematical, citation or reproduction errors via [GitHub Issues](https://github.com/LamKappa/research-results/issues). Include the identifier, claim and first disputed step or a minimal non-sensitive reproduction. For sensitive, security or confidential attribution concerns, contact LamKappa through an established private channel. If you need a channel, request one without disclosing the matter or attaching material. Keep sensitive details out of public issues and pull requests.

## Human review and AI use

**1 January 2027.** For packing with dispatch deadlines, the human contributor has reviewed the approach to analyzing the online rules and understands the main ideas. No claim is made about understanding every technical step.

AI tools were used in developing the proofs. See the [checks for the individual results](verification.md).
