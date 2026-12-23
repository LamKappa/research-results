# AI contribution and review

**A Randomized 2.13-Competitive Algorithm for Closed Online TSP with Known Locations**  
`online-rtsp/known-locations-expected/v1` · AI research candidate

Chang Xu (LamKappa) set the research direction, the scope of the result and the requirements for online execution, accounting and verification. Chang maintains the release. OpenAI models in Codex carried out substantial research, programming, testing and writing in November and December 2026. GPT-6 in Codex was used for the preparation of this edition. The historical record does not establish a unique model version for every earlier step. This description identifies roles and assigns no human mathematical authorship.

| Work | Contribution |
|---|---|
| Research direction | The human research brief prioritized general inputs, joint pricing of group work and reconnection, the usual static 3/2 construction, and a fixed-calendar guarantee. It also pointed to work on realizing distributions online. |
| Algorithm and analysis | AI work developed the common trip, possible return cuts, missed-site reconnection, purchase of root copies, adaptive restart, finite rows and error analysis. The [research history](research/route.md) identifies the retained mechanisms and where earlier reasoning needed revision. |
| Adversarial checks | AI readers tested interrupted appointments, retained roots and the probability assigned to an empty action. The last check produced the T50 example in the paper. |
| Computation | AI-generated programs constructed and evaluated the profiles. The release contains the selected inputs and exact checkers. The optimization that selected the profiles is outside the proof. The certificate calculations use integers and explicitly directed bounds. |
| Manuscript | AI work prepared the English text, source references, native vector figures, numerical appendix, reader commands and version records. The paper distinguishes existing results and adaptations. |
| Additional checks | Separate AI readers rederived parts of the argument, challenged the execution and randomization, and checked the revised text. One implemented a separate aggregation method. A different reader examined the numerical source, including that implementation. The two aggregators share their local price generator. The [verification record](verification.md) specifies which checks are independent and which inputs they share. |

Review changed the presentation and implementation details. A wide batch now has one eligibility snapshot and an explicit split of the selected service list. The restart reads the cost of the chosen row. The phase error is bounded for each nonempty action relative to the empty one. The arithmetic audit corrected the direction of an auxiliary exponential bound. None of these changes assumes independent customer arrivals.

**Lean formalization is incomplete.** This edition relies on the mathematical manuscript and reproducible exact calculations. The readers saw the candidate and had access to the relevant supporting records. Their checks can have correlated errors. No human proof review is claimed. This manuscript has not been peer reviewed. No priority claim is made.
