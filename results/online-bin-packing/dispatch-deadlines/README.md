# Optimal Rules for Online Bin Packing with Dispatch Deadlines

**online-bin-packing/dispatch-deadlines · v1 · AI research candidate · 14 December 2026**

In Online Bin Packing with Dispatch Deadlines (OBP-DD), the best deterministic competitive factor is **16/7**. First-Fit attains it. So does a rule using just three priority classes for the smallest item in a bin, even with arbitrary deterministic choices within a class. Earliest-Fit has factor **7/3**. All these values hold for both the absolute and asymptotic ratios.

**Best-Fit credit.** A contributor recalls that Chiang, Hon, Iwama and Yang announced the tight value **27/10** during the ISAAC 2026 Best Paper Award Presentation. The [official program](https://www.algo-door.com/isaac2026/program.html) identifies the talk, authors and time. It does not document the numerical claim. With the value known, this project derived a self-contained proof and verified it in Lean. We claim neither priority for the value nor a difference from the speakers' proof. Theorem 6 establishes both the absolute and asymptotic ratios for our stated tie-break. The recollection concerns the numerical value alone.

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Lean entry point](formal/Candidate.lean) · [Statement map and verification](verification.md)

## Why the minimum item matters

Online and offline bins have unit capacity. Each item reveals its real arrival time, size in (0,1] and real dispatch deadline on arrival. Its deadline may equal its arrival time. Assignment is immediate and irrevocable. All arrivals at a given time are processed in input order before dispatches. Each bin leaves by its earliest deadline. The objective counts bins used against a clairvoyant offline optimum. Input length is unknown.

The general deterministic lower bound allows a fresh bin even when reuse is possible, and permits voluntary early dispatch. The formal model keeps records of all used bins. A rule can skip a record it has already dispatched. Conversely, dispatching at the current earliest deadline realizes any allowed assignment sequence. The Any-Fit rules below reuse a feasible bin whenever possible and keep bins until due.

For a fixed comparison of two feasible bins using the arriving size, the bins' size multisets and their relative opening order, require an actual Any-Fit algorithm that always chooses the pairwise winner. In this class optimality has a test involving **ordinary packing alone**. Whenever the minimum sizes of the k bins sum to at most one, their combined load must be at least 7(k−1)/9. The premise means that one item from each bin can share an offline dispatch when the items arrive together. Any violation of the load condition can be turned into a strict asymptotic gap by supplying tiny items to the offline packing.

| Claim suffix | Result | Paper |
| --- | --- | --- |
| #opt | General lower bound allowing voluntary openings and early dispatch. The First-Fit bound is known. | Theorem 1, pp. 2, 5–8 |
| #test | Necessary and sufficient bin-minimum condition for realizable fixed pairwise comparisons. | Theorem 2, pp. 3–4 |
| #cutoff | Requiring First-Fit only through size θ guarantees optimality for the whole class exactly when θ ≥ 1/3. | Theorem 3, pp. 8–9 |
| #classes | Cutoffs 2/9 and 1/3 suffice. No one cutoff guarantees optimality for every tie-break. | Theorem 4, pp. 10, 13 |
| #ef | Earliest-Fit minimizes the existing deadline before placement, with arbitrary ties. | Theorem 5, p. 11 |
| #bf | Best-Fit maximizes existing load, with the oldest bin first on ties. | Theorem 6, pp. 12, 14–15 |

The test has no generality claim for arbitrary history- or deadline-dependent priorities. Sections 5 and 6 use separate arguments for choices outside that test. The bounds concern bin counts. No randomized ratio or implementation time bound is claimed.

## Context and credit

Chiang, Hon, Iwama and Yang, [ISAAC 2026](https://doi.org/10.4230/LIPIcs.ISAAC.2026.24) and [full version](https://arxiv.org/abs/2611.08792v1), proved a 16/7 lower bound for Any-Fit, the matching First-Fit result and an 11/5 general deterministic lower bound (Theorems 2, 4 and 5). The paper uses their four-bin pattern, deadline bisection and grouping of first items. Section 6 of the proceedings paper asked how to narrow the general gap and whether Best-Fit matches First-Fit. It left the Best-Fit value undetermined. The contributor recalls the announcement at the subsequent talk in Hangzhou on 9 December 2026, 11:00–11:30.

That talk inspired this project. The work draws extensively on the paper and may also reflect the presentation. The main advances relative to the written comparison are the general deterministic 16/7 lower bound, the bin-minimum criterion and the guarantees for families of priority rules. The Best-Fit proof also uses classical weights and size ranges, credited in the manuscript.

## Reproduction and citation

Compile the 16-page paper from the supplied source with pdfLaTeX, TeX Live 2026, New PX, microtype and TikZ. It draws both figures internally. Use a fresh working directory.

```sh
export SOURCE_DATE_EPOCH=1797206400 FORCE_SOURCE_DATE=1
for pass in 1 2 3; do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex || exit 1
done
```

Lean requires the [pinned toolchain](formal/lean-toolchain) and [dependency lock](formal/lake-manifest.json). Follow the [verification procedure](verification.md).

## Tools and reuse

A contributor suggested deadline separation and the investigation of Earliest-Fit and opening order. ChatGPT (GPT-6 Pro, as identified by the contributor) was used for the initial stock and Best-Fit arguments. Codex was used for the structural results, Earliest-Fit, proof revision, formalization, writing and AI checks. No human proof review or peer review is claimed. LamKappa serves solely as release maintainer.

Original text, LaTeX, figures, tables and documentation are licensed under [CC BY 4.0](licenses/CC-BY-4.0.txt). Original code, Lean files and project configuration are licensed under [Apache-2.0](licenses/Apache-2.0.txt). See the [rights map](LICENSE.md) for official terms, the adapted page design and third-party exceptions.

## Citation and reports

*Optimal Rules for Online Bin Packing with Dispatch Deadlines*. AI research candidate, version 1, 14 December 2026. `online-bin-packing/dispatch-deadlines/v1`. For a specific claim append its suffix from the table, for example `online-bin-packing/dispatch-deadlines/v1#test`. Cite the original sources for their results. When discussing the Best-Fit value, preserve the attribution to the reported announcement and distinguish it from this proof.

Report ordinary mathematical, citation or reproduction errors via [GitHub Issues](https://github.com/LamKappa/research-results/issues). Include the identifier, claim and first disputed step or a minimal non-sensitive reproduction. For sensitive, security or confidential attribution concerns, contact LamKappa through an established private channel. If you need a channel, request one without disclosing the matter or attaching material. Keep sensitive details out of public issues and pull requests.
