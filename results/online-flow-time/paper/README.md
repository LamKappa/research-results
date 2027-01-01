# Online Flow Time with Finite Lists of Processing Times

**AI research candidate · online-flow-time/paper/v3 · Manuscript version 2 · 1 January 2027**

[Paper, 18 pages](paper.pdf) · [Source](paper.tex) · [Model](model.md) · [Main Lean statement](formal/OFT/Main.lean#L45) · [Build the proofs](formal/README.md) · [Verification](verification.md) · [Research path](research/route.md)

We study **online flow time minimization** on one preemptive unit-speed machine. Each job announces a finite list of possible processing times at release. The lists may differ across jobs. With at most $m$ entries and largest-to-smallest ratio at most $\mu$ per list, the optimal competitive ratio is $\Theta(\min(m,\mu))$ for both deterministic and randomized policies.

The analysis also applies to [**operation flow time scheduling**](https://doi.org/10.4230/LIPIcs.ESA.2026.128), the model of gradually revealed jobs in ESA 2026, §2. In this model the scheduler sees just the current operation. We obtain a linear bound without a size estimate, advance knowledge of $m$ or extra speed.

This revision changes the exposition only. The [previous text](https://github.com/LamKappa/research-results/blob/2c9f4ebb4fc14caafcefdf2778d861cd5fbc4fa9/results/online-flow-time/paper/paper.pdf) and the [verification record](verification.md) distinguish the manuscript and evidence versions.

## T1

Put $s=\min(m,\mu)$. The [main theorem](paper.pdf#page=3) compares total flow time to the same-speed optimum that knows the true sizes and all releases.

$$
s\ \le\ \mathrm{CR}_{\mathrm{rand}}(\mathcal L(m,\mu))\ \le\ \mathrm{CR}_{\mathrm{det}}(\mathcal L(m,\mu))\ \le\ 24(1+s).
$$

One policy works without either bound or the number of jobs. It tracks the largest gap seen so far, counting the gap from zero. Candidate $i$ is the sum of the first $i$ gaps. Dividing it by their maximum gives at most $i$ and at most the span of the list. The rule handles long lists with narrow spans and short lists with wide spans in the same instance.

| Range | A single common list in real time | Lower bound |
|---|---|---|
| $1<\mu\le m$ | $m$ equally spaced entries from $1$ through $\mu$ | $\mu$ |
| $\mu\ge m\ge2$ | $1,2,\ldots,m-1,\mu$ | $m$ |

The [lower bound](paper.pdf#page=11) holds even with advance disclosure of the common list and the entire release plan. The input is fixed independently of the policy's random tape. In slots, [integer lists](paper.pdf#page=5) approach the bound for any real cap. For $s=1$ each job's size is known at release and the exact ratio is one.

## T2

**The general operations problem.** In [online flow time minimization with gradually revealed jobs](https://doi.org/10.4230/LIPIcs.ESA.2026.128), the scheduler sees the first operation and learns the next length only when the current operation ends. In the ESA 2026 unit-slot model, with no estimate and no advance knowledge of $m$, the [one-third rule](formal/OFT/Visible.lean#L83) gives $24(1+m)$. The [original quarter rule](formal/OFT/Visible.lean#L98), including its preference for the shortest active operation, gives $32(1+m)$ and $96m_2$, where $m_2$ counts positive operations in a largest chunk.

This answers the linear-bound question in [ESA 2026, §6](https://doi.org/10.4230/LIPIcs.ESA.2026.128). The randomized $\Omega(m)$ lower bound is due to Lindermayr, Schäfer, Schlöter and Stougie, Theorem 27. The new analysis [groups waiting jobs by offline labels](paper.pdf#page=10). Two cuts share a single volume charge for each group.

## T3

[Families of lists](paper.pdf#page=11) can be much easier than the worst instance with the same count and span. For each candidate, divide its value by the largest gap through that candidate, including the gap from zero. Write $\rho(S)$ for the maximum of these ratios. For a nonempty family of reusable lists, the optimal ratios have order $\sup_S\rho(S)$. [Equation (4.1)](paper.tex#L743) gives a stronger per-list lower bound. For each fixed list $S$ and every $\varepsilon>0$, this lower bound also holds over inputs with pairwise disjoint lists $\lambda_j S$ at real scales $1\le\lambda_j\le1+\varepsilon$.

## T4

[A certified lower estimate](paper.pdf#page=13) at release, $0<p_j^-\le p_j\le\mu p_j^-$, restores the joint bound for sequential operations. The first simulated operation ends at the larger of the estimate and the first actual operation length. In slots round the estimate up first. Without estimates the two ratios lie in $[m,24(1+m)]$.

## T5

[Sharp cases](paper.pdf#page=14) include both common lists in the table. A common pair $a<b$ has exact ratio $\min(2,b/a)$. A common list whose largest gap is its first entry has exact ratio equal to its span.

## T6

[Job-specific pairs](paper.pdf#page=14) separate the order of growth from the leading constant. With unannounced future arrivals, each deterministic policy has worst-case ratio at least three, even for integer pairs of span at most $47/19$ and a known job count. Whether randomized policies attain two on all pairs, or deterministic ones attain three, remains open here.

## Building and citing the paper

The [TeX source](paper.tex) is self-contained. Use pdfLaTeX with Latin Modern and the packages listed in the preamble. Compile in a clean directory until the references are stable. The resulting paper has 18 pages.

~~~sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex
~~~

For the formal proof, start with [the statement map and build guide](formal/README.md). The [research path](research/route.md) identifies the scheduling structure inherited from prior work and the change in the counting argument. [Verification](verification.md) separates the independent AI replay from the additional kernel checks.

*Online Flow Time with Finite Lists of Processing Times*. AI-generated research manuscript, version 2, 1 January 2027. [GitHub online-flow-time/paper/v3](https://github.com/LamKappa/research-results/tree/online-flow-time/paper/v3/results/online-flow-time/paper). To report a mathematical or reproduction issue, include the tag, the disputed step or declaration and a minimal example in the [repository issue tracker](https://github.com/LamKappa/research-results/issues). Keep confidential material out of public reports.

Chang Xu (LamKappa) maintains this release. [Contributions and AI use](AI.md) explains how the paper and proofs were produced. No human proof review is claimed. Original text, figures, TeX and data use CC BY 4.0. Original Lean proofs and code use Apache-2.0. See [rights, adaptation credits and exceptions](LICENSE.md).

## Human review and AI use

**1 January 2027.** The human contributor has reviewed and understood the scheduling framework for jobs with finite lists of possible processing times, without claiming to understand every detail of the analysis.

AI tools helped develop the proofs. [Scope of the Lean checks](verification.md).
