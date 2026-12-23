## v1 · initial · 23 December 2026

Lean formalization is incomplete. This release provides the written proof and reproducible numerical certificates.

All customer locations and service durations are given in advance. Release times are revealed online. For every fixed release schedule independent of the private random bits, the expected time to complete service and return to the depot is at most 2.13 times the offline optimum. The algorithm uses at most 256 private fair bits. Feasibility and the polynomial bit bound hold on every tape. The competitive guarantee is in expectation for each fixed input.

The [deterministic 2.19 algorithm](https://github.com/LamKappa/research-results/blob/ce029784e2efebfb5118b05ed28d7cecb7ed66de/results/online-rtsp/known-locations/README.md) has its own paper and Lean evidence.

[Paper (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Proof and checks](verification.md) · [Certificates](certificate-guide.md).
