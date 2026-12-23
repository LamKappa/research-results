# A Randomized 2.13-Competitive Algorithm for Closed Online TSP with Known Locations

**online-rtsp/known-locations-expected · v1 · AI research candidate**

**Lean formalization is incomplete.** The evidence is a written proof and reproducible exact certificates. No human proof review is claimed. This manuscript has not been peer reviewed.

[Read the paper · 48 pages](paper.pdf) · [LaTeX](paper.tex) · [Model](model.md) · [Verification](verification.md) · [Replay the certificates](certificate-guide.md)

This is **closed Online Release-Time TSP (RTSP)** with **known locations**, **release times revealed online** and **known nonpreemptive service times**, including zero. The vehicle knows all labels and symmetric distances initially. A calendar may be chosen adversarially before the private bits are drawn. Requests with locations first disclosed at release and an adversary that changes the calendar in response to the vehicle are outside the theorem.

## What is guaranteed

[T1 on the first page](paper.tex#L255) gives one randomized online algorithm. On every finite rational instance and every such fixed calendar,

$$
100 \mathbb{E}[A_{\mathrm{alg}}]\le 213 \mathrm{OPT}.
$$

The expectation is over **at most 256 private fair bits** for the whole run. Every tape gives a feasible trip, services every label at or after its release and returns to the depot. The time bound is polynomial in the full binary input length on every tape. The cost comparison uses the offline optimum of the original instance. It contains no additive term. T1 gives no 2.13 bound for a specified tape.

## Why measure the trip twice?

A first visit can leave both delay and an unfinished tour. The same amount of remaining travel can require a different second scan depending on how much time the first visit consumed. Even two equally likely bills can make the price at their average too low. [Section 1.1](paper.pdf#page=2) gives an example with just two numbers.

The vehicle keeps the service history that it actually followed. Old locations can be made available as roots for future connections by paying for another visit. The proof controls the positive error in this first bill before applying a nonlinear continuation price. A second saving comes from comparing several ways to return after the same early trip.

| Reader's question | Where to start |
|---|---|
| How does the vehicle act, in order? | [Section 13](paper.pdf#page=35) |
| How does a ticket become a schedule? | [Section 5, including the A0 example](paper.pdf#page=10) |
| How are missed sites reconnected? | [Sections 7–8](paper.pdf#page=15) |
| Which past costs can the next visit absorb? | [Sections 9–10](paper.pdf#page=21) |
| How can many groups use the same private bits? | [Section 11](paper.pdf#page=28) |
| What turns the calculations into a guarantee for all inputs? | [Section 12](paper.pdf#page=32) and [Appendix C](paper.pdf#page=42) |

## Comparison and sources

On the shared rational inputs with zero service time, the model is closed **Online TSP with Known Locations (OLTSP-L)**. See [Bampis, Escoffier, Hahn and Xefteris, Section 3](https://arxiv.org/html/2210.14722v3#S3). Their [general-metric 3/2 algorithm](https://arxiv.org/html/2210.14722v3#S4) considers all service orders and has exponential running time in general. Their [Section 8](https://arxiv.org/html/2210.14722v3#S8) describes the polynomial 5/2 baseline. T1 compares with the latter on the common inputs. The known positive service times are handled in [Lemma 1](paper.tex#L361).

The [deterministic companion at its fixed version](https://github.com/LamKappa/research-results/blob/ce029784e2efebfb5118b05ed28d7cecb7ed66de/results/online-rtsp/known-locations/paper.pdf) gives a pointwise guarantee of 2.19. It remains a separate result. The two approaches share geometric ideas. Type 13 in [Section 10.1](paper.tex#L2064) adapts the early and late roots developed in the deterministic work and described in its Section 5. That working comparison predates these public editions. The present proof derives the randomized bound directly. See the [research path](research/route.md) for the changes to the method and [AI contributions](AI.md) for review responsibilities.

## What to reproduce

The [54 profiles](certificates/index.tsv) specify choices. The [saved columns, such as A0](certificates/outputs/A0.txt) are checkable claims about their costs. The [driver](certificates/replay.py) provides both a short interval check and a full reconstruction. The latter recomputes every column twice and separately audits the curves used by the two aggregators.

[Small exact examples](examples.py) illustrate the service clock, appointment split and rounding. From this directory, use Python 3.11 or later. The full mode also requires a local C++17 compiler with signed and unsigned 128-bit integers. Allow several hours for the full run. No network access or optimization package is needed.

```sh
python3 -IB certificates/replay.py quick
python3 -IB certificates/test_damage.py
python3 -IB examples.py
python3 -IB certificates/replay.py full --jobs 2
```

The quick check assumes the stored prices. The standalone examples use small cases. To rebuild one table with both methods, use `python3 -IB certificates/replay.py example` for T49. The [reproduction guide](certificate-guide.md) gives expected values, intermediate modes, exact arithmetic and resource requirements. These programs check the certificate. The online algorithm itself is specified and proved in the paper. Its enumeration constants are too large for a practical dispatch application.

## Building and citing the paper

Use pdfLaTeX three times in a clean directory containing only [paper.tex](paper.tex). The five vector figures are drawn in TikZ in the same file. The tested distribution was TeX Live 2026 with pdfTeX 1.40.29, New PX and New TX. Keep that environment fixed for a byte comparison.

```sh
export SOURCE_DATE_EPOCH=1797984000 TZ=UTC
for pass in 1 2 3
do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error -file-line-error paper.tex || exit 1
done
```

Suggested citation — *A Randomized 2.13-Competitive Algorithm for Closed Online TSP with Known Locations*. AI-generated research manuscript, version 1, 23 December 2026. `online-rtsp/known-locations-expected/v1#T1`. Maintained by Chang Xu (LamKappa). Cite the fixed version and indicate that the claim is in expectation.

[Rights and reuse](LICENSE.md) cover original text, figures and data under CC BY 4.0 and original code under Apache-2.0. To report a mathematical or reproduction issue, use the [repository issue channel](https://github.com/LamKappa/research-results/issues) with the version, claim, page or table, and a minimal reproducible discrepancy. Do not include private information.
