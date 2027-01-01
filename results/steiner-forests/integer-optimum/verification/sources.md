# References and mathematical dependencies

The numbers below match [the bibliography](../paper.pdf#page=108). We distinguish results quoted for comparison, ideas developed further here and arguments or code carried over from earlier versions. The local proofs and implementations are part of this article and its [formal sources](../formal/README.md). The notes record the evidence available for each attribution. They do not constitute a priority survey.

## Historical comparisons

|Reference|Location checked|Use here|
|---|---|---|
|1 · Agrawal, Klein and Ravi|[STOC 1991](https://doi.org/10.1145/103418.103437) and [journal record](https://doi.org/10.1137/S0097539792236237), corroborated in 10 and 13|Factor two for the unit requirements. Metadata and the accounts in 10 and 13 were available, without the original complete articles for 1.|
|2 · Ahmadi et al.|[Theorem 1, Algorithms 2 and 9](https://arxiv.org/pdf/2504.11398v1)|First improvement below two. The description in §1 distinguishes the use of autarkic pairs from this paper's recursive calls.|
|3 · Byrka, Grandoni and Traub|[Section 1](https://doi.org/10.1007/s10107-026-02407-4)|Distinguishes Forest-BCR from the benchmark in Theorem 1.1.|
|4 · Byrka, Grandoni, Rothvoß and Sanità|[Authors' text, §5, Theorem 21, p. 19](https://people.idsia.ch/~grandoni/Pubblicazioni/BGRS12jacm.pdf#page=19) and [published article](https://doi.org/10.1145/2432622.2432628)|Given a minimizing partition, apply the expected bound to each part and sum. Theorem 3 uses the derandomization in §6. Neither version is invoked by Algorithm 1.|
|6 · Correia|[Dated manuscript](https://github.com/Toolbloxindex/solved-problems/blob/main/research/steiner-forest-39-20-approximation/paper.tex), 16 December 2026, main theorem|Reports 39/20 against the integer optimum and describes chronological packing. The link is mutable. We checked the statement in a dated copy. We did not verify the proof.|
|10 · Goemans and Williamson|[Theorem 2.4 and §3](https://doi.org/10.1137/S0097539793242618)|Primal–dual constrained forests and the historical benchmark.|
|13 · Gupta and Traub|[Theorem 1.1 and §§3–5](https://arxiv.org/pdf/2511.18460v1)|The integer benchmark 1.994 and the ideas of active connections and contraction gains. The estimates needed here are proved separately.|

The authors' text used for 4 has SHA-256 fe3077cd87117fd1eeb7bc7371b1f286cd8f97e28e4d9c9ff61ef0880102295e. The snapshot of 6 has SHA-256 a6e1c42e6445b153590e6efd433de1ec1e69e5904efd0ad38b1885b8825175b6.

## Technical antecedents

|Reference|Role and proof location|
|---|---|
|5 · Cheshm Jahan et al.|[Public description](https://prove2.me/missions/Improved_Steiner_Forest_Approximation_via_Cut_Spaces) credited by the earlier papers for the demand-coordinate criterion. This attribution follows the earlier public record. We did not recheck the page for this edition. The joint measurement argument is supplied in §2.4 and the weighted deletion argument in §6.5.4. No claim about acceptance, numerical guarantee or priority is needed.|
|7 · Edmonds and Johnson|[§3](https://doi.org/10.1007/BF01580113) for the parity method. Appendix E.2.2 proves the marginal version used here.|
|8 · Fleiner and Frank|[Proposition 1](https://egres.elte.hu/qp/egresqp-09-03.pdf#page=2) motivates the cut argument. Appendix E supplies the required nesting proof.|
|9 · Georgiadis, Italiano and Kosinas|[p. 47:3](https://doi.org/10.4230/LIPIcs.ESA.2021.47) for the viewpoint via back edges. The bound for the extra coordinates is proved in Appendix E.2.1.|
|11 · Goldberg and Tarjan|[§2](https://doi.org/10.1145/48014.61051) for push and relabel. Appendix F.3.1 gives a complete variant and proves its bound and choice of the least maximum closure.|
|12 · Groß et al.|[ITCS article](https://doi.org/10.4230/LIPIcs.ITCS.2018.31) for the component width analogy. Replay charges the maximum representative prize.|
|14 · Iwata and Yamaguchi|[Theorem 1.1](https://arxiv.org/pdf/1906.04062#page=4) concerns a path of nonzero group label. Section 6.2 and Appendix A.2 prove the many-test construction and projection with each edge paid once.|
|15 · Khuller, Raghavachari and Young|[Theorem 1](https://doi.org/10.1007/BF01294129) motivates a distance versus cost tradeoff. Appendix B.3.3 proves the multiple-contact construction and attachment guarantees.|
|16 · Li et al.|[Preprint, Appendix A.1](https://arxiv.org/pdf/2612.27841v1#page=20) for covering each terminal at the same total rate. Section 5 constructs its own finite distribution and allows multiple components with separate maxima. No numerical guarantee from the preprint is used.|
|17 · Picard|[Maximum closure](https://doi.org/10.1287/mnsc.22.11.1268) for the optimization problem, identified from the metadata and abstract. Sections 7.3 and F.3.1 give the particular selection, implementation and bound used here.|

## Previous work on this algorithm

**18.** [Earlier algorithm](https://github.com/LamKappa/research-results/tree/468293b543ed45ec2a196833b34455ba27155cf0/results/steiner-forests/approximation). Theorem A concerns a different cost-dependent LP. Theorem B bounds the mean of a single-path sampler against the integer optimum. Theorem C includes that sampler and an output carrying its bit count. Sections 2–3, 4.2, 5–11, 13–16 and 18 provide antecedents for the search, pricing, common refunds and recursion, measurement comparisons, implementation and figures. Here a separate support on the original input is required before contracting the free edges. No dominance or transfer of the sampling ratio is asserted.

**19.** [Integer version](https://github.com/LamKappa/research-results/tree/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum). The procedure, action witness and integer guarantee of 1.6563 are retained. Lemma 16 already allows compatible budgets. Its application to Proposition 1 specializes to residual optima. The joint result requires that the same comparison work for each minimal completion, with the weighted mean charge before the best replay is chosen and one refund vector across all children. See [the statement map](theorems.md), [the scope note and comparison](../proof.md), and [the replay record](../verification.md).
