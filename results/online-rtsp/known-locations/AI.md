# AI contribution and review

**A 2.19-Competitive Algorithm for Closed Online TSP with Known Locations**  
`online-rtsp/known-locations/v1` · AI research candidate

The work was developed with OpenAI models in Codex during November and December 2026. GPT-6 in Codex was used to prepare this edition. The historical records do not identify a single model version for every earlier calculation. Chang Xu (LamKappa) set the research direction and maintains the release. The mathematical work, code, checks and writing below involved substantial AI generation. No human proof review is claimed.

| Work | Contribution and scope |
| --- | --- |
| Problem and method | The research brief called for a uniform deterministic result on general rational metrics, online feasibility, joint pricing of routing and reconnection, and a static 3/2 baseline. The AI research work developed the grouping, timed visits, candidate comparisons and proof of T1. The [research path](research/route.md) separates inherited ideas and revisions. |
| Derivation | AI systems developed the suffix charges, service projection, two-level reachability comparison, stopping rule, ordered path tables and continuous certificate inequalities. The [paper](paper.pdf) identifies the literature used and its limits. |
| Computation | AI-generated programs supported the construction of finite tables, exact arithmetic checks, small-instance tests and searches for failures. The accepted constants are fixed. The proof checks universal coverage separately from any search that produced the constants. |
| Formalization | AI systems wrote Lean definitions and proofs of the event protocol, physical log, offline comparator, policy, charged stack machine, geometric and static routines and finite checks. The [source kit](certificates/README.md) also contains AI-generated reconstruction and test code. |
| Writing | AI systems drafted, translated and edited the English exposition, drew the native vector figures, checked references against public sources, and prepared this edition's reader documentation. |
| Independent AI checks | A separate reviewer rebuilt the frozen expanded proof from source. Additional readers checked mathematical correspondence, manuscript revisions, the clean reconstruction and technical provenance. The mathematical reader saw the proposed claim and earlier proof, then compared revisions. The package and provenance readers had different remits. See the [verification record](verification.md). |

The reviews led to concrete changes. The stay calculation distinguishes nominal time from realized savings. Removing a group from a timing list preserves its service obligations. The execution description now records the shortened sequence of physical stops and its handover clock. Prefix tables are stored by level to control repeated computation.

Reviewers and generators can share model families and systematic errors. An AI check does not confer peer review, human mathematical authorship or publication priority. The [rights statement](LICENSE.md) identifies the release maintainer and material covered by each license.
