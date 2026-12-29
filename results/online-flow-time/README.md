# Online flow time

**[Online Flow Time with Finite Lists of Processing Times](paper/README.md)** · Web v2 · [Paper and Lean v1](https://github.com/LamKappa/research-results/releases/tag/online-flow-time/paper/v1) · AI research candidate

[Paper (PDF)](paper/paper.pdf) · [Hexagon 2612.07077v1](https://hexagonmath.org/2612.07077v1) · [LaTeX](paper/paper.tex) · [Lean theorem](paper/formal/OFT/Main.lean#L45) · [Verification](paper/verification.md) · [Model](paper/model.md) · [Contributions](paper/AI.md) · [History](paper/CHANGELOG.md)

## Two ways to learn a job's size

| Information at release | Guarantee | Lean |
|---|---|---|
| A list with at most m possible sizes and span at most μ | Put s = min(m, μ). The lower bound is s, and one deterministic policy achieves 24(1 + s). | [Theorem 1](paper/formal/OFT/Main.lean#L45) |
| Only the first operation, with each successor revealed on completion | With at most m operations per job, the unit-slot guarantee is 24(1 + m). The policy knows neither m nor the total job count. | [Slot guarantee](paper/formal/OFT/Visible.lean#L83) |
| A common two-entry list with sizes a and b, where 0 < a < b | The optimal competitive ratio is exactly min(2, b/a). | [Theorem 5](paper/formal/OFT/T5.lean#L97) |

The machine has unit speed and permits preemption. The objective is the sum of the jobs’ flow times. The benchmark knows all releases and true processing times. In the first row, span is measured **within each list**. Lists can differ between jobs. The lower bound holds for randomized schedulers on inputs fixed independently of their random bits.

## Operation flow time scheduling

In [Online Flow Time Minimization with Gradually Revealed Jobs](https://drops.dagstuhl.de/storage/00lipics/lipics-vol388-esa2026/html/LIPIcs.ESA.2026.128/LIPIcs.ESA.2026.128.html), Lindermayr, Schäfer, Schlöter and Stougie ask in §6 whether a linear competitive ratio is possible. The second row addresses that question in their integer-slot model without a size estimate. The randomized lower bound of order m is theirs (Theorem 27). [The original quarter threshold](paper/formal/OFT/Visible.lean#L98) also has a linear bound under the new analysis.

## Why a common list matters

If each job can have its own pair, deterministic policies have a lower bound of three even with a known job count, provided future arrivals remain unannounced. This is a lower bound only. The [proof of Theorem 6](paper/formal/OFT/Counted.lean#L47) makes the information restriction explicit.

## AI research path

[Research record and sources](paper/research/route.md) · [Paper](paper/paper.pdf) · [Verification](paper/verification.md)

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../assets/research/online-flow-time/paper/b59bbb991c133737-dark.png">
  <img src="../../assets/research/online-flow-time/paper/b59bbb991c133737-light.png" alt="Research path for Online Flow Time with Finite Lists of Processing Times">
</picture>

[All research paths](../../RESEARCH.md)
