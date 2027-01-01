# AI contribution and review

*A 2.087-Approximation for Closed Offline TSP with Release Times and Service Durations*  
`offline-rtsp/three-windows/v1` · AI research candidate

Chang Xu (LamKappa) set the research direction and maintains this release. The research brief sought a uniform offline bound on general symmetric metrics, retained the static 3/2 baseline and encouraged grouping and joint accounting for the early and late parts of a route. The project used OpenAI models in Codex. GPT-6 in Codex prepared this edition. The development record does not establish a model version for every earlier calculation. No human proof review is claimed. The work has not been peer reviewed.

| Part | Role of AI |
| --- | --- |
| Research | Developed the coloured suffix calculation, methods for extending forests, the three-window construction and the proof of the closed-schedule guarantee. The [research path](research/route.md) and [bibliography](https://github.com/LamKappa/research-results/blob/6d11ad377063202e50942a83130b8ed049f39c09/results/offline-rtsp/three-windows/paper.tex#L2275) identify antecedents and reused ideas. |
| Computation | Explored candidates, checked small examples, constructed price data and wrote exact checking programs. The certificate check is independent of how the table was found. |
| Formalization | Wrote the offline Lean definitions, algorithms and proofs using the [shared foundations](formal/README.md#reused-foundations). These include program and bit-cost statements, physical output, the continuous comparisons and independent auxiliary results. |
| Writing | Prepared and revised the English text, native diagrams, release documentation and proof correspondence. Checked bibliographic details and the scopes of the cited work. |
| Review | A non-author AI reviewer rebuilt the proof in a separate empty workspace. Further AI readers separately rederived the main argument and auxiliary steps, recomputed the certificate, checked attribution, rebuilt the English paper and reviewed its rendered pages. See [verification](verification.md). |

The checks prompted changes. The bound on total travel plus waiting is now distinguished from a false bound on waiting alone. The example of an odd cut now gives positive weight to a forest row consistent with the displayed capacities. The schedule grid distinguishes the service threshold from the departure bin. The one-window result states its rational coverage input explicitly.

Reviewer and generator models can share systematic errors. Independent checks here describe separate work by AI readers on specified artifacts, on the same host. They do not imply independent human evaluation, publication priority or validation of a production routing system. See [rights and attribution](LICENSE.md).
