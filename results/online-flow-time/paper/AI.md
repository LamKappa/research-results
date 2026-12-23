# Contributions and AI use

**AI research candidate · `online-flow-time/paper/v1` · 23 December 2026**

Chang Xu (LamKappa) maintains the release. The manuscript is credited as AI-generated. The maintenance role carries no mathematical authorship or proof-review credit.

A human contributor proposed the finite-list problem, asked for a comparison with interval predictions and gradual revelation, and singled out arbitrary two-entry lists. The contributor requested consistent notation, independent scrutiny of the linear bound for operations, and a presentation centered on the joint dependence on list size and span.

OpenAI models working through Codex developed the arguments and prepared the paper, proof project and documentation in December 2026.

| Activity | Scope |
|---|---|
| Algorithm and proof | Adapted the existing queue and stack method and the effective-class analysis, grouped waiting jobs by the labels of jobs unfinished offline, and combined the two cuts. |
| Lower bounds | Constructed the finite input law, the correction for a large last gap, the disjoint scales and the deterministic three-job construction. Early scheduling simulations helped explore pairs. The argument for job-specific pairs concerns deterministic policies with unannounced future releases. |
| Information and exact cases | Derived the reduction for a certified estimate. Applied the classical FIFO comparison and virtual SRPT to the sharp cases. |
| Formalization | Developed a Lean 4 model and proof project, including the service trajectory, external histories, expected costs and offline optimum. The proof terms rely on Lean and the listed dependencies. |
| Review and revision | Other AI readers tested the statements and replayed the code on the same host. One review found that a fixed label type could allow ties to depend on the total job count. The revised model matches visible job IDs across arbitrary finite input sizes. |
| Writing | Prepared the English text, mathematical graphics, source files, proof guide and research history. The [layout credit](LICENSE.md#attribution) identifies the adapted source and changes. |

No human proof review is claimed. There is no claim of peer review or priority. The non-author reviewers were AI readers and may share systematic errors with the models that prepared the work. The release retains the checked mathematical text and proof inputs. The change to the manuscript for distribution is confined to the reuse paragraph on page 16.

[Research path](research/route.md) · [Verification](verification.md) · [Rights](LICENSE.md)
