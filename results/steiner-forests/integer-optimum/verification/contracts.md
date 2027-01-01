# Twenty independent specification checks

[Verification](../verification.md) · [Article](../paper.pdf) · [Statement map](theorems.md) · [Machine-readable links](contracts.json) · [Input and replay summary](lp/replay.json)

An AI reviewer who did not implement the LP extension formulated these tests from the problem and the algorithm and compiled them against the fixed extension. The files import the proof. The solver imports neither test file. They check explicit propositions about all the inputs quantified in each test, including the two specified boundary examples. They supply no additional assumptions to the proof.

Items 1–14 use the namespace `IndependentSFJournal` in [SpecReview.lean](../formal/Audit/SpecReview.lean). Items 15–20 use `IndependentSFBoundaries` in [BoundaryReview.lean](../formal/Audit/BoundaryReview.lean). All locations below refer to the present version.

|No.|Declaration|Article|Scope|
|---:|---|---|---|
|1|[`input_domain`](../formal/Audit/SpecReview.lean#L12)|2.1, F.1|The sheet can have the given vertex count and both list lengths, with their sum as its count. See the input definition for the actual endpoints and cost fields.|
|2|[`numerators_denominators`](../formal/Audit/SpecReview.lean#L17)|2.1, F.1|Every nonnegative rational has an encoding by a natural numerator and a positive denominator.|
|3|[`full_graph_point`](../formal/Audit/SpecReview.lean#L23)|1.1, 3.4|At any real feasible assignment, the very same answer connects every original name, is acyclic, and satisfies the cost bound. The original capacities satisfy the box and all demand cuts.|
|4|[`all_binary_vectors`](../formal/Audit/SpecReview.lean#L43)|1.1, 3.4|Both directions of the projection hold for every binary original vector, including one selecting redundant edges.|
|5|[`optima_and_failure`](../formal/Audit/SpecReview.lean#L63)|1.1, 3.4|Rejection agrees with real infeasibility. On success, rational assignments attain the two real minima, with the cost chain and the zero case.|
|6|[`printed_matrix`](../formal/Audit/SpecReview.lean#L91)|1.1, 3.4|Only the printed columns are needed. The combined quadratic count, retention of all original columns and nonzero terms apply to the sparse matrix.|
|7|[`rational_input_flows`](../formal/Audit/SpecReview.lean#L107)|3.2|The rational support before any contraction has a signed flow for each demand separately with the required edge bounds and conservation.|
|8|[`single_ledger`](../formal/Audit/SpecReview.lean#L124)|3.1|For each minimal parent completion there is one charge and one refund vector for all slots. Each actual purchase admits its own residual subset.|
|9|[`fractional_children`](../formal/Audit/SpecReview.lean#L141)|3.2|For an active parent in the written rational system, each child has coordinatewise smaller or equal support and satisfies the cost decrease with the parent's refunds.|
|10|[`sparse_at_call`](../formal/Audit/SpecReview.lean#L151)|3.4|At a call, the number of observed rows and the sizes of the local and across-slot conditions have the stated linear bounds. The global quadratic bound also counts all flows.|
|11|[`explicit_stop`](../formal/Audit/SpecReview.lean#L159)|2.2, 3.4|A prefix already serving the demands returns the empty additional edge set at every remaining depth.|
|12|[`preresampling`](../formal/Audit/SpecReview.lean#L166)|3.1, 5.4|The pre-replay charge uses the terminal bill, low maxima and untouched prizes, or one step of the full finite outcome sum with its weights.|
|13|[`scalar_ledger`](../formal/Audit/SpecReview.lean#L176)|3.1, 5.6.4, 9.1|The exact constants include the depth, trial count, structural allowance of $141\sigma_c T$ and the separate closure loss $(\sigma_c+\omega_c)Y$.|
|14|[`exact_program`](../formal/Audit/SpecReview.lean#L191)|F.2, F.5, F.6|A single trace carries both word accounts for the pair. The five-stack machine terminates and every completed run has that encoding within the bit bound. A separate machine prints the matrix for that input. The table is uniquely decodable at fixed dimensions.|
|15|[`real_signed_rows`](../formal/Audit/BoundaryReview.lean#L11)|3.2|On the sparse support rows at a prefix, every real point meets the coordinate bounds, the internal-edge rule and the signed balances for each demand.|
|16|[`real_input_support`](../formal/Audit/BoundaryReview.lean#L50)|3.2|The actual sparse matrix always includes support on the empty prefix, even on the rejection branch.|
|17|[`separate_slot_columns`](../formal/Audit/BoundaryReview.lean#L60)|3.2|Child addresses coincide exactly when both slot and inner key coincide. Different branches keep separate child variables.|
|18|[`integer_real_lift`](../formal/Audit/BoundaryReview.lean#L68)|3.4|A feasible original edge set lifts at its actual cost with rational coordinates that also satisfy the real rows.|
|19|[`free_bridge`](../formal/Audit/BoundaryReview.lean#L82)|3.2|A single zero-price bridge with two opposite demands, a self-pair and an isolated vertex must have original coordinate one at every real feasible point.|
|20|[`no_edges_cases`](../formal/Audit/BoundaryReview.lean#L103)|2.1, 3.2|Empty lists give a successful empty answer at any vertex count. A separated pair in a two-vertex graph with no edges gives rejection and an infeasible relaxation.|

The reported axiom list for `input_domain` is empty. The other nineteen checks use only the ordinary Lean axioms listed in the [verification record](../verification.md). The independent builds used the same machine, compiler and pinned dependencies. Review of the correspondence between the prose and these declarations is a separate step.
