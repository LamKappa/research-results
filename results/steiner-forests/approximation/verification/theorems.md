# Correspondence between the paper and Lean

**steiner-forests/approximation · v2 · AI research candidate**

This index covers three main results and seventeen named supporting statements. Each locator gives a PDF page and the line on which the claim begins in the single-file source. The formal source is the same for all entries. These comparisons are by AI. No human proof review is claimed for the manuscript as a whole.

| Bound item | SHA-256 |
| --- | --- |
| [Manuscript](../paper.tex) | `6b33587414be65f606d588554107ae5a3a4ff9888765ad6e13059d02e9b18dcb` |
| [PDF](../paper.pdf) | `45ee7fcea57dac814920c8ea5b3afb77b550993f3ecbe98083dd4fd0bd985d49` |
| [Lean and Lake inputs](inputs.json) | `9055a70e5a4fa7f5b2a8413997f81a3a562a44bb391424fc4bb754b5164fec6d` |

A **joint** entry uses multiple declarations for the parts of one statement. A **chain** entry is the conclusion of linked declarations at the parameters stated in the paper. A **specialization** uses more specific inputs. A pointer concerns the mathematical assertion and the relevant time contract. It does not assert a line-by-line translation of a prose proof.

There are 200 distinct linked theorems. The project entry prints the transitive axioms of 140 of these names. The 60 additional names are checked by importing the same compiled project and querying them explicitly. The [machine-readable index](claims.json) specifies the declaration name, source and line, axiom set and query group. The [verification record](../verification.md) explains the builds, checks and limits.

| Paper statement | PDF page | Source line | Correspondence |
| --- | ---: | ---: | --- |
| [Theorem A](#thm-forest) | [1](../paper.pdf#page=1) | [154](../paper.tex#L154) | Joint |
| [Theorem B](#thm-random) | [2](../paper.pdf#page=2) | [183](../paper.tex#L183) | Joint |
| [Theorem C](#thm-resources) | [2](../paper.pdf#page=2) | [194](../paper.tex#L194) | Joint |
| [Proposition 1. Common comparison](#prop-common) | [4](../paper.pdf#page=4) | [385](../paper.tex#L385) | Chain |
| [Lemma 2. Simultaneous rounding](#lem-round) | [5](../paper.pdf#page=5) | [452](../paper.tex#L452) | Chain |
| [Lemma 3. Descent](#lem-descent) | [6](../paper.pdf#page=6) | [509](../paper.tex#L509) | Chain |
| [Lemma 4. Replay](#lem-replay) | [7](../paper.pdf#page=7) | [616](../paper.tex#L616) | Chain |
| [Lemma 5. Group identity](#lem-identity) | [8](../paper.pdf#page=8) | [681](../paper.tex#L681) | Chain |
| [Lemma 6. Simultaneous prices](#lem-prices) | [9](../paper.pdf#page=9) | [767](../paper.tex#L767) | Chain |
| [Lemma 7. Search without a prescribed root](#lem-scanner) | [11](../paper.pdf#page=11) | [906](../paper.tex#L906) | Chain |
| [Lemma 8. Deletion test](#lem-delete) | [14](../paper.pdf#page=14) | [1161](../paper.tex#L1161) | Specialization |
| [Lemma 9. Simultaneous lists](#lem-lists) | [15](../paper.pdf#page=15) | [1240](../paper.tex#L1240) | Joint |
| [Proposition 10. Search and rejection](#prop-reject) | [19](../paper.pdf#page=19) | [1496](../paper.tex#L1496) | Chain |
| [Lemma 11. Sparsity](#lem-cographic) | [21](../paper.pdf#page=21) | [1641](../paper.tex#L1641) | Chain |
| [Proposition 12. Physical comparison](#prop-physical) | [23](../paper.pdf#page=23) | [1860](../paper.tex#L1860) | Chain |
| [Lemma 13. Common edge capacities](#lem-transport) | [24](../paper.pdf#page=24) | [1950](../paper.tex#L1950) | Chain |
| [Lemma 14. Realization](#lem-send) | [28](../paper.pdf#page=28) | [2213](../paper.tex#L2213) | Chain |
| [Lemma 15. Local concentration](#lem-density) | [34](../paper.pdf#page=34) | [2730](../paper.tex#L2730) | Chain |
| [Lemma 16. Response rule](#lem-rates) | [39](../paper.pdf#page=39) | [3129](../paper.tex#L3129) | Chain |
| [Lemma 17. Loss in separating meetings](#lem-partition) | [43](../paper.pdf#page=43) | [3386](../paper.tex#L3386) | Chain |

<a id="thm-forest"></a>

## Theorem A

Page [1](../paper.pdf#page=1), [source line 154](../paper.tex#L154).

For every graph word, including zero costs, repeated pairs and isolated vertex identifiers, the same deterministic edge set and the same LP occur in the inequalities. optimal_values supplies both rational minimizers for the real objectives. valid_for_all fixes every original incidence coordinate, even on a redundant support. genuine and impossible handle disconnection. Sparse support preserves the cost, walks and ordinary bound. The support rows test each signed flow separately. The preliminary and infeasible exits need only the initial rows. This comparison is between optimum values and leaves the ordinary cut LP without an improved gap claim.

Joint.complete produces the forest and LP to which the quality theorem applies. The program returns neither an optimum value nor a proof as output. No input certificate or LP solving time is used.

| Lean theorem | Source | Axiom query |
| --- | --- | --- |
| `R85.Input.Sparse.optimal_values` | [Sparse.lean L15](../formal/RP/SF85/Sparse.lean#L15) | entry |
| `R85.Input.Sparse.approximation` | [Sparse.lean L32](../formal/RP/SF85/Sparse.lean#L32) | entry |
| `R85.Input.Sparse.valid_for_all` | [Sparse.lean L39](../formal/RP/SF85/Sparse.lean#L39) | entry |
| `R85.Input.Sparse.genuine` | [Sparse.lean L43](../formal/RP/SF85/Sparse.lean#L43) | entry |
| `R85.Input.Sparse.impossible` | [Sparse.lean L46](../formal/RP/SF85/Sparse.lean#L46) | entry |
| `R85.Input.Instance.point_count` | [Support.lean L22](../formal/RP/SF85/Support.lean#L22) | entry |
| `R85.Input.Instance.same_walk` | [Support.lean L54](../formal/RP/SF85/Support.lean#L54) | entry |
| `R85.Input.Instance.same_opt` | [Support.lean L79](../formal/RP/SF85/Support.lean#L79) | entry |
| `R85.Input.Instance.same_ordinary` | [Support.lean L105](../formal/RP/SF85/Support.lean#L105) | entry |
| `R85.Input.Instance.same_bill` | [Support.lean L77](../formal/RP/SF85/Support.lean#L77) | entry |
| `R85.Input.Instance.same_serves` | [Support.lean L68](../formal/RP/SF85/Support.lean#L68) | entry |
| `R85.Input.Instance.same_forest` | [Support.lean L73](../formal/RP/SF85/Support.lean#L73) | entry |
| `R85.Input.Instance.same_capacity` | [Support.lean L116](../formal/RP/SF85/Support.lean#L116) | entry |
| `R85.Solver.take_min` | [BothOpt.lean L42](../formal/RP/SF85/BothOpt.lean#L42) | entry |
| `R85.Solver.initial_all` | [QuickRows.lean L30](../formal/RP/SF85/QuickRows.lean#L30) | entry |
| `R85.Solver.initial_price` | [QuickRows.lean L39](../formal/RP/SF85/QuickRows.lean#L39) | entry |
| `R85.Matrix.supports_eq` | [FlowRows.lean L100](../formal/RP/SF85/FlowRows.lean#L100) | entry |
| `R85.Matrix.control_eq` | [OfferRows.lean L54](../formal/RP/SF85/OfferRows.lean#L54) | entry |
| `R85.Matrix.gate_eq` | [OfferRows.lean L68](../formal/RP/SF85/OfferRows.lean#L68) | entry |
| `R85.Matrix.lifts_all` | [WrittenLP.lean L60](../formal/RP/SF85/WrittenLP.lean#L60) | entry |
| `R85.Matrix.sound_real` | [Projection.lean L8](../formal/RP/SF85/Projection.lean#L8) | entry |
| `Tempo.Joint.complete` | [SyncFinal.lean L71](../formal/RP/Tempo/SyncFinal.lean#L71) | entry |

<a id="thm-random"></a>

## Theorem B

Page [2](../paper.pdf#page=2), [source line 183](../paper.tex#L183).

The program computes a bit count from the input. For each valid seed the output is a forest serving every indexed pair if feasible. expected uses a sum over the full integer interval. The two inverse identities of Tempo.Source.allSeeds (FairBits.lean, line 53) identify it with the uniform fixed-length mean. The low-bit split passes a uniform suffix to each ticket. The comparator is integer optimum. impossible applies to every seed. zero identifies the same deterministic forest for all seeds on feasible zero-optimum inputs.

budget is the explicit linear-times-width bound. drawing and the single-path evaluator take a graph and that many bits, without expanding the family of seeds. The integer-seed feasibility result is stronger than needed.

| Lean theorem | Source | Axiom query |
| --- | --- | --- |
| `R85.Input.Sparse.impossible` | [Sparse.lean L46](../formal/RP/SF85/Sparse.lean#L46) | entry |
| `R85.Input.Sparse.zero` | [Sparse.lean L67](../formal/RP/SF85/Sparse.lean#L67) | entry |
| `R85.Input.Sparse.always` | [Sparse.lean L54](../formal/RP/SF85/Sparse.lean#L54) | entry |
| `R85.Input.Sparse.expected` | [Sparse.lean L61](../formal/RP/SF85/Sparse.lean#L61) | entry |
| `R85.Input.Sparse.budget` | [Sparse.lean L80](../formal/RP/SF85/Sparse.lean#L80) | entry |
| `Tempo.Source.Toss.requested` | [Toss.lean L58](../formal/RP/Tempo/Toss.lean#L58) | entry |
| `Tempo.Source.Toss.expected` | [Toss.lean L62](../formal/RP/Tempo/Toss.lean#L62) | entry |
| `Tempo.Joint.drawing` | [SyncFinal.lean L55](../formal/RP/Tempo/SyncFinal.lean#L55) | entry |
| `Tempo.Joint.Given.sample` | [SyncRandom.lean L81](../formal/RP/Tempo/SyncRandom.lean#L81) | entry |
| `Tempo.Source.little` | [FairBits.lean L29](../formal/RP/Tempo/FairBits.lean#L29) | entry |
| `Tempo.Source.roundTrip` | [FairBits.lean L45](../formal/RP/Tempo/FairBits.lean#L45) | entry |
| `R85.Program.expected` | [Random.lean L134](../formal/RP/SF85/Random.lean#L134) | additional |
| `R85.Lottery.identity` | [CoinRead.lean L43](../formal/RP/SF85/CoinRead.lean#L43) | additional |
| `R85.Solver.sampling` | [Sample.lean L34](../formal/RP/SF85/Sample.lean#L34) | entry |
| `R85.Orders.size` | [Orders.lean L11](../formal/RP/SF85/Orders.lean#L11) | entry |
| `R85.Menu.rounded_bound` | [Dyadic.lean L217](../formal/RP/SF85/Dyadic.lean#L217) | additional |

<a id="thm-resources"></a>

## Theorem C

Page [2](../paper.pdf#page=2), [source line 194](../paper.tex#L194).

One graph-only program emits the answer, the actual LP and the number of bits. A second takes also the prescribed bits. For each program the same trace pays both charges. same_program hides the tariff from the input word. The trace covers the executed tests, operators and folds. bounded_record gives reduced numerator and denominator bounds. Operational includes arithmetic evaluation and a fixed binary implementation. The output and the LP are not supplied as advice.

The two bounds use the list lengths and the larger parameter including identifier and rational widths. Compilation, lowering and Complete include input and output. The raw LP printer is separate. printed counts rows and constraint terms, all_coefficients bounds the entries, and table_sep plus storage give prefix separation with dimensions fixed and the claimed stream length. These are uniform existence statements for finite programs.

| Lean theorem | Source | Axiom query |
| --- | --- | --- |
| `Tempo.Joint.complete` | [SyncFinal.lean L71](../formal/RP/Tempo/SyncFinal.lean#L71) | entry |
| `Tempo.Report.whole` | [Whole.lean L58](../formal/RP/Tempo/Whole.lean#L58) | entry |
| `Tempo.Joint.one_run` | [SyncFinal.lean L60](../formal/RP/Tempo/SyncFinal.lean#L60) | entry |
| `Tempo.Joint.drawing` | [SyncFinal.lean L55](../formal/RP/Tempo/SyncFinal.lean#L55) | entry |
| `Tempo.Joint.Trace.accounts` | [SyncBill.lean L54](../formal/RP/Tempo/SyncBill.lean#L54) | entry |
| `Tempo.Joint.same_program` | [SyncBoth.lean L41](../formal/RP/Tempo/SyncBoth.lean#L41) | entry |
| `Tempo.Joint.bounded_record` | [SyncBoth.lean L17](../formal/RP/Tempo/SyncBoth.lean#L17) | entry |
| `Tempo.Joint.Arithmetic.computes` | [SyncRead.lean L84](../formal/RP/Tempo/SyncRead.lean#L84) | entry |
| `Tempo.Bin.compiled` | [Compiler.lean L25](../formal/RP/Tempo/Compiler.lean#L25) | entry |
| `Tempo.Stack.stack_transfer` | [Five.lean L15](../formal/RP/Tempo/Five.lean#L15) | entry |
| `Tempo.Stack.single_output` | [Five.lean L38](../formal/RP/Tempo/Five.lean#L38) | entry |
| `Tempo.Joint.Strong.lowered` | [SyncFinal.lean L20](../formal/RP/Tempo/SyncFinal.lean#L20) | entry |
| `Tempo.Source.Sheet.read_unique` | [SolverTime.lean L9](../formal/RP/Tempo/SolverTime.lean#L9) | entry |
| `Tempo.Joint.certified_step` | [SyncClip.lean L50](../formal/RP/Tempo/SyncClip.lean#L50) | entry |
| `Tempo.Joint.certified_sales` | [SyncClip.lean L80](../formal/RP/Tempo/SyncClip.lean#L80) | entry |
| `Tempo.Joint.Given.control` | [SyncFile.lean L347](../formal/RP/Tempo/SyncFile.lean#L347) | entry |
| `Tempo.Joint.Given.linear` | [SyncFile.lean L432](../formal/RP/Tempo/SyncFile.lean#L432) | entry |
| `Tempo.Write.exact` | [Fields.lean L78](../formal/RP/Tempo/Fields.lean#L78) | entry |
| `Tempo.Stack.raw` | [RawBits.lean L38](../formal/RP/Tempo/RawBits.lean#L38) | entry |
| `Tempo.Source.Sheet.print` | [PrintLP.lean L50](../formal/RP/Tempo/PrintLP.lean#L50) | entry |
| `R85.Input.Sparse.printed` | [Sparse.lean L115](../formal/RP/SF85/Sparse.lean#L115) | entry |
| `R85.Input.Sparse.all_coefficients` | [TableBits.lean L57](../formal/RP/SF85/TableBits.lean#L57) | entry |
| `R85.Input.Sparse.distinct` | [Wire.lean L83](../formal/RP/SF85/Wire.lean#L83) | entry |
| `R85.Input.Sparse.storage` | [Envelope.lean L84](../formal/RP/SF85/Envelope.lean#L84) | entry |
| `R85.Wire.table_sep` | [Wire.lean L32](../formal/RP/SF85/Wire.lean#L32) | entry |

<a id="prop-common"></a>

## Proposition 1. Common comparison

Page [4](../paper.pdf#page=4), [source line 385](../paper.tex#L385).

For each fixed prefix the high pass and the list are public. For each minimal completion choose one high comparison and its group charge and use its routing in the sale calculation. posted receipts and simultaneously cover every finite subset of the authorized list, with the same refund vector. The latter inclusion even excludes already paid or newly bought edges from the residual. book_ready includes empty exposure.

The public construction at a prefix is timed by the fixed program in C. The comparison completion is a proof parameter only.

| Lean theorem | Source | Axiom query |
| --- | --- | --- |
| `R85.Net.Track.levels_ok` | [TrackStage.lean L59](../formal/RP/SF85/TrackStage.lean#L59) | entry |
| `R85.Net.sold_book` | [Ordering.lean L66](../formal/RP/SF85/Ordering.lean#L66) | entry |
| `R85.Net.book_ready` | [Ordered.lean L21](../formal/RP/SF85/Ordered.lean#L21) | additional |
| `R85.Net.ordered_valid` | [Ordered.lean L53](../formal/RP/SF85/Ordered.lean#L53) | entry |
| `R85.Orders.valid` | [GeneralGraph.lean L38](../formal/RP/SF85/GeneralGraph.lean#L38) | entry |
| `R85.Market.Posted.receipt` | [Postings.lean L16](../formal/RP/SF85/Postings.lean#L16) | entry |
| `R85.Net.simultaneously` | [BadgeRefund.lean L50](../formal/RP/SF85/BadgeRefund.lean#L50) | entry |
| `R85.Bid.noticed` | [Bids.lean L49](../formal/RP/SF85/Bids.lean#L49) | additional |
| `R85.Bid.seen_cost` | [Bids.lean L55](../formal/RP/SF85/Bids.lean#L55) | additional |
| `R85.Net.y_cover` | [Cuts.lean L111](../formal/RP/SF85/Cuts.lean#L111) | additional |
| `Tempo.Joint.Public.upper` | [SyncProposal.lean L765](../formal/RP/Tempo/SyncProposal.lean#L765) | entry |
| `Tempo.Joint.Given.row` | [SyncProposal.lean L789](../formal/RP/Tempo/SyncProposal.lean#L789) | entry |

<a id="lem-round"></a>

## Lemma 2. Simultaneous rounding

Page [5](../paper.pdf#page=5), [source line 452](../paper.tex#L452).

The order index is an occurrence, with its own mask list and physical set. universal applies to every admissible vector of refunds after one public corner has been chosen. The slot inequality uses the child bound and charges a union at most the sum of the prices. The public and sparse objectives agree.

The recorded decisions give the same corner as the successive comparisons. The schedules and explicit LP use this corner.

| Lean theorem | Source | Axiom query |
| --- | --- | --- |
| `R85.Pack.universal` | [UniformBound.lean L44](../formal/RP/SF85/UniformBound.lean#L44) | entry |
| `R85.Pack.point_bill` | [Compression.lean L163](../formal/RP/SF85/Compression.lean#L163) | additional |
| `R85.Pack.point_conflict` | [Compression.lean L171](../formal/RP/SF85/Compression.lean#L171) | additional |
| `R85.Pack.refund_error` | [Compression.lean L212](../formal/RP/SF85/Compression.lean#L212) | additional |
| `R85.Orders.exact_objective` | [SparsePack.lean L18](../formal/RP/SF85/SparsePack.lean#L18) | entry |
| `R85.Jobs.same` | [Rolling.lean L41](../formal/RP/SF85/Rolling.lean#L41) | entry |
| `R85.Market.PublicRows.slot` | [Execution.lean L58](../formal/RP/SF85/Execution.lean#L58) | additional |

<a id="lem-descent"></a>

## Lemma 3. Descent

Page [6](../paper.pdf#page=6), [source line 509](../paper.tex#L509).

Apply the drift inequality with the common group variable, then use Outcomes.step for an arbitrary nonnegative excess. The formal delta equals the certified descent allowance ν. The exact available margin strictly exceeds it. The overhang is zero at the chosen depth, including when the reference cost is zero.

This is an inequality on the chosen children. The tree size is accounted for in C.

| Lean theorem | Source | Axiom query |
| --- | --- | --- |
| `R85.Market.PublicRows.drift` | [Execution.lean L79](../formal/RP/SF85/Execution.lean#L79) | additional |
| `R85.Pack.numeric` | [UniformBound.lean L60](../formal/RP/SF85/UniformBound.lean#L60) | entry |
| `R85.Outcomes.step` | [Node.lean L27](../formal/RP/SF85/Node.lean#L27) | additional |
| `R85.overhang_end` | [Node.lean L68](../formal/RP/SF85/Node.lean#L68) | additional |
| `R85.Program.cost` | [Deterministic.lean L82](../formal/RP/SF85/Deterministic.lean#L82) | additional |
| `R85.Program.cost_at_depth` | [Deterministic.lean L97](../formal/RP/SF85/Deterministic.lean#L97) | additional |

<a id="lem-replay"></a>

## Lemma 4. Replay

Page [7](../paper.pdf#page=7), [source line 616](../paper.tex#L616).

The trial keeps actual vertices. Its real part and the prefix are available to replay. The bill is bounded by the real bill, the ghost-link bill and the sum of maximum prizes. With the empty trial the ordinary upper bound is twice total growth.

Only a recorded history and the trial are used. The final pruning step is separate.

| Lean theorem | Source | Axiom query |
| --- | --- | --- |
| `R85.Net.replay_result` | [Replay.lean L82](../formal/RP/SF85/Replay.lean#L82) | additional |
| `R85.Net.ordinaryUpper` | [Replay.lean L104](../formal/RP/SF85/Replay.lean#L104) | additional |
| `R85.Net.trial_delivery` | [TrialReplay.lean L70](../formal/RP/SF85/TrialReplay.lean#L70) | additional |
| `R85.Net.Track.read_ok` | [TrackLeaders.lean L42](../formal/RP/SF85/TrackLeaders.lean#L42) | additional |

<a id="lem-identity"></a>

## Lemma 5. Group identity

Page [8](../paper.pdf#page=8), [source line 681](../paper.tex#L681).

The comparison starts with the real indices in the prefix and the completion. The group charge is the ghost bill plus rent. Clock.build turns the same charge into a sum over the positive intervals. A live position identifies one chamber and different live chambers have disjoint active positions.

The comparison grouping is existential and does not select the public solution.

| Lean theorem | Source | Axiom query |
| --- | --- | --- |
| `R85.Net.comparison_trial` | [ComparisonFee.lean L70](../formal/RP/SF85/ComparisonFee.lean#L70) | additional |
| `R85.Net.original_trial` | [ComparisonFee.lean L36](../formal/RP/SF85/ComparisonFee.lean#L36) | additional |
| `R85.Net.group_price` | [ComparisonFee.lean L13](../formal/RP/SF85/ComparisonFee.lean#L13) | additional |
| `R85.Net.group_rank` | [Groups.lean L59](../formal/RP/SF85/Groups.lean#L59) | additional |
| `R85.Clock.build` | [RecordClock.lean L59](../formal/RP/SF85/RecordClock.lean#L59) | additional |
| `R85.Era.chamber_group` | [Cohort.lean L33](../formal/RP/SF85/Cohort.lean#L33) | additional |
| `R85.Era.total_ages` | [TrafficBill.lean L64](../formal/RP/SF85/TrafficBill.lean#L64) | additional |

<a id="lem-prices"></a>

## Lemma 6. Simultaneous prices

Page [9](../paper.pdf#page=9), [source line 767](../paper.tex#L767).

For fixed nonnegative prizes and a stable forest the price vector precedes the new request. Stable marked edges have the endpoint bounds. The actual zero-prize pruning and exchange lemma even keep an extra overlap credit, which can be discarded. Subsequent stabilization never raises the score.

The explicit price table and tree label routine replace the existential withdrawal set. Their cost is included in the high-pass program.

| Lean theorem | Source | Axiom query |
| --- | --- | --- |
| `R85.Net.stable_exchange` | [StableExchange.lean L26](../formal/RP/SF85/StableExchange.lean#L26) | additional |
| `R85.Net.Track.price_ok` | [TrackPrice.lean L60](../formal/RP/SF85/TrackPrice.lean#L60) | additional |
| `R85.Net.prices_total` | [TreeOffer.lean L74](../formal/RP/SF85/TreeOffer.lean#L74) | additional |
| `R85.Net.Anchored.prune_opt` | [AnchorProgram.lean L73](../formal/RP/SF85/AnchorProgram.lean#L73) | additional |
| `R85.Net.Anchored.exchange` | [AnchorExchange.lean L78](../formal/RP/SF85/AnchorExchange.lean#L78) | additional |
| `R85.Net.Track.change_ok` | [TrackSwap.lean L31](../formal/RP/SF85/TrackSwap.lean#L31) | additional |
| `Tempo.Joint.Given.salesPrice` | [SyncGraph.lean L432](../formal/RP/Tempo/SyncGraph.lean#L432) | entry |
| `Tempo.Joint.Given.settle` | [SyncGraph.lean L799](../formal/RP/Tempo/SyncGraph.lean#L799) | entry |

<a id="lem-scanner"></a>

## Lemma 7. Search without a prescribed root

Page [11](../paper.pdf#page=11), [source line 906](../paper.tex#L906).

The high search tests each choice of largest prize and each gap shift. The Gain interface gives a joining set and positive claims. Keeping a spanning tree on the component of the claims preserves the strict inequality. The empty answer implies Settled for every joining subgraph, including the empty request.

The certified width and shift count are absolute constants. The program scans the represented vertices, uses stored pair tables and returns actual indices. Numeric magnitudes do not determine the number of empty scales to traverse.

| Lean theorem | Source | Axiom query |
| --- | --- | --- |
| `R85.Net.Band.Desk.trial_ok` | [DeskScanner.lean L39](../formal/RP/SF85/DeskScanner.lean#L39) | additional |
| `R85.Net.Band.Desk.blank` | [DeskScanner.lean L78](../formal/RP/SF85/DeskScanner.lean#L78) | additional |
| `R85.Net.Band.Desk.verified` | [DeskScanner.lean L93](../formal/RP/SF85/DeskScanner.lean#L93) | additional |
| `R85.Net.Band.Covered.all` | [BandGuarantee.lean L43](../formal/RP/SF85/BandGuarantee.lean#L43) | additional |
| `R85.Net.Band.band_separation` | [BandGuarantee.lean L69](../formal/RP/SF85/BandGuarantee.lean#L69) | additional |
| `R85.Net.Collection.found_gain` | [FindGain.lean L83](../formal/RP/SF85/FindGain.lean#L83) | additional |
| `Tempo.Joint.Given.bandChart` | [SyncProposal.lean L595](../formal/RP/Tempo/SyncProposal.lean#L595) | additional |
| `Tempo.Joint.Given.reader` | [SyncProposal.lean L641](../formal/RP/Tempo/SyncProposal.lean#L641) | entry |

<a id="lem-delete"></a>

## Lemma 8. Deletion test

Page [14](../paper.pdf#page=14), [source line 1161](../paper.tex#L1161).

The general retirement theorem takes a routing of the original names, a set of edges to retire, physically realized masks and a zero-kernel test. Use one coordinate mask for each acquired demand name. This gives every original demand on the single remaining support. No rank-only or parity-only solution is being returned.

This lemma is for the comparison. The algorithm tests the public restrictions and physical witnesses, without reading the hidden labels.

| Lean theorem | Source | Axiom query |
| --- | --- | --- |
| `R85.Net.retire` | [Parity.lean L122](../formal/RP/SF85/Parity.lean#L122) | additional |
| `R85.Net.routes_of_completion` | [Parity.lean L63](../formal/RP/SF85/Parity.lean#L63) | additional |
| `R85.Net.mask_orthogonal` | [Parity.lean L97](../formal/RP/SF85/Parity.lean#L97) | additional |
| `R85.Port.on_attachments` | [PortMasks.lean L84](../formal/RP/SF85/PortMasks.lean#L84) | additional |

<a id="lem-lists"></a>

## Lemma 9. Simultaneous lists

Page [15](../paper.pdf#page=15), [source line 1240](../paper.tex#L1240).

For every binary matrix with the promised column bound and every positive integer parameter the same pages give the omission bound, short lists of meeting columns and simultaneous faithfulness for every subset of the retained rows. The fast implementation equals the mathematical menu, including its exact length. The Resolves predicate uses the original coordinates.

The fixed-parameter result uses all_tables for the input pair of parameters, together with valid. The distinct tolerance variant simultaneous would only choose some sufficient parameter, so it is not used for the exact page count.

| Lean theorem | Source | Axiom query |
| --- | --- | --- |
| `Tickets.all_subsets` | [Matrix.lean L72](../formal/RP/Ticket/Matrix.lean#L72) | entry |
| `Tickets.fast_equal` | [Tape.lean L78](../formal/RP/Ticket/Tape.lean#L78) | entry |
| `Tickets.weighted_correct` | [Weighted.lean L22](../formal/RP/Ticket/Weighted.lean#L22) | entry |
| `Tickets.schedule_length` | [Schedule.lean L55](../formal/RP/Ticket/Schedule.lean#L55) | entry |
| `Tickets.schedule_rate` | [Schedule.lean L61](../formal/RP/Ticket/Schedule.lean#L61) | entry |
| `Tempo.Matrix.Input.valid` | [Delivery.lean L45](../formal/RP/Tempo/Delivery.lean#L45) | entry |
| `Tempo.Matrix.Input.bit_program` | [BitMenu.lean L45](../formal/RP/Tempo/BitMenu.lean#L45) | entry |
| `Tempo.Matrix.Input.all_tables` | [Five.lean L49](../formal/RP/Tempo/Five.lean#L49) | entry |

<a id="prop-reject"></a>

## Proposition 10. Search and rejection

Page [19](../paper.pdf#page=19), [source line 1496](../paper.tex#L1496).

For one fixed history and minimal completion the refund is constructed from the routing and last labels before choosing prices. The authorized-subset deletion theorem applies at once. On rejection the charges of all positive intervals use one comparison. The full-pivot maximization dominates the mixture only in the sum. sponsor, every_time, enough_slots, covered_total and tier_space account for the four error contributions. The formal price_after statement reserves 5005 epsilon units per table plus ten times the missing mass. The manuscript displays how the four terms fit and invokes that conservative allowance. The two averages prove the 10000 epsilon bound.

The hidden grouping is for the inequality. The timed price loop uses only the actual named tables and the results of public tests.

| Lean theorem | Source | Axiom query |
| --- | --- | --- |
| `R85.Net.simultaneously` | [BadgeRefund.lean L50](../formal/RP/SF85/BadgeRefund.lean#L50) | entry |
| `R85.Net.GeneralRows.expanded_actions` | [FullDelete.lean L22](../formal/RP/SF85/FullDelete.lean#L22) | entry |
| `R85.Era.Season.Scene.personal` | [FullSweep.lean L31](../formal/RP/SF85/FullSweep.lean#L31) | entry |
| `R85.Era.Season.Scene.receipt` | [AllLevels.lean L55](../formal/RP/SF85/AllLevels.lean#L55) | entry |
| `R85.Era.Season.Scene.price_after` | [Wage.lean L66](../formal/RP/SF85/Wage.lean#L66) | entry |
| `R85.Era.Season.Scene.total_cost` | [AllLevels.lean L40](../formal/RP/SF85/AllLevels.lean#L40) | entry |
| `R85.Parcel.failed` | [Dive.lean L65](../formal/RP/SF85/Dive.lean#L65) | entry |
| `R85.Parcel.applies` | [Quoted.lean L90](../formal/RP/SF85/Quoted.lean#L90) | entry |
| `R85.Era.Season.Scene.Board.sponsor` | [AllAges.lean L46](../formal/RP/SF85/AllAges.lean#L46) | entry |
| `R85.Era.Season.Scene.Board.every_time` | [PaidEverywhere.lean L73](../formal/RP/SF85/PaidEverywhere.lean#L73) | entry |
| `R85.Era.Season.Scene.Board.enough_slots` | [MatchedSlots.lean L61](../formal/RP/SF85/MatchedSlots.lean#L61) | entry |
| `R85.Era.Season.Scene.Board.covered_total` | [NetIncome.lean L72](../formal/RP/SF85/NetIncome.lean#L72) | entry |
| `R85.Era.Season.Scene.tier_space` | [Wage.lean L51](../formal/RP/SF85/Wage.lean#L51) | entry |
| `R85.Era.Season.Scene.universal` | [GeneralGraph.lean L23](../formal/RP/SF85/GeneralGraph.lean#L23) | entry |
| `R85.Era.Season.Scene.all_tests` | [GeneralGraph.lean L27](../formal/RP/SF85/GeneralGraph.lean#L27) | entry |

<a id="lem-cographic"></a>

## Lemma 11. Sparsity

Page [21](../paper.pdf#page=21), [source line 1641](../paper.tex#L1641).

Use an edge routing for one owner or a laminar family for the public signatures. After quotient and restriction, choose one representative per distinct nonzero image. Both potential codes obey the stronger disjunction that the count is at most the rank or at most three times the rank minus three. In the distinguished case the rank is positive. This yields both displayed bounds, even though Hierarchy.sparse itself prints only the first.

A rank bound for the proof only. It requires no enumeration of all supports.

| Lean theorem | Source | Axiom query |
| --- | --- | --- |
| `R85.Net.user_code` | [Cographic.lean L145](../formal/RP/SF85/Cographic.lean#L145) | additional |
| `R85.Net.class_bound` | [Cographic.lean L161](../formal/RP/SF85/Cographic.lean#L161) | additional |
| `R85.Hierarchy.code` | [PublicRank.lean L15](../formal/RP/SF85/PublicRank.lean#L15) | entry |
| `R85.Hierarchy.sparse` | [PublicRank.lean L25](../formal/RP/SF85/PublicRank.lean#L25) | entry |
| `R85.Hierarchy.represented` | [PublicRank.lean L51](../formal/RP/SF85/PublicRank.lean#L51) | entry |
| `R85.PotentialCode.sparse` | [SparseCode.lean L156](../formal/RP/SF85/SparseCode.lean#L156) | additional |

<a id="prop-physical"></a>

## Proposition 12. Physical comparison

Page [23](../paper.pdf#page=23), [source line 1860](../paper.tex#L1860).

One enabled packet and one root family with the printed bounds are fixed. Under the request and disjointness conditions a sale passes the actual test, or the same choice of optional sets controls their path unions and the sum of unselected charges. Moving the latter and the purchased rewards to the left gives the displayed inequality. For a sale use the strict test in Sells with sum_prizes, keeping the rows above the threshold. The later accounting predicate Used alone would only give a weaker inequality. The empty-vertex case has no positive record or pivot and reduces to the empty comparison.

Only failure is compared to the hidden forest. The finite searches use the graph, registered base and table. Different owner estimates are realized against common posted prices.

| Lean theorem | Source | Axiom query |
| --- | --- | --- |
| `R85.Era.Docket.all_physical` | [TrueQuote.lean L63](../formal/RP/SF85/TrueQuote.lean#L63) | entry |
| `R85.Era.Docket.clearance` | [TrueQuote.lean L51](../formal/RP/SF85/TrueQuote.lean#L51) | entry |
| `R85.Era.Docket.underwritten` | [TrueQuote.lean L27](../formal/RP/SF85/TrueQuote.lean#L27) | entry |
| `R85.Era.Docket.settlement` | [HandOff.lean L64](../formal/RP/SF85/HandOff.lean#L64) | entry |
| `R85.Net.Tower.final_job` | [FullSum.lean L50](../formal/RP/SF85/FullSum.lean#L50) | entry |
| `R85.Net.Folded.print` | [FullSum.lean L81](../formal/RP/SF85/FullSum.lean#L81) | entry |
| `R85.Parcel.first_sell` | [ScreenAll.lean L40](../formal/RP/SF85/ScreenAll.lean#L40) | entry |
| `R85.Parcel.no_sell` | [ScreenAll.lean L48](../formal/RP/SF85/ScreenAll.lean#L48) | entry |
| `R85.Parcel.sells_at` | [Dive.lean L50](../formal/RP/SF85/Dive.lean#L50) | entry |
| `R85.Parcel.collect` | [TakeOrder.lean L53](../formal/RP/SF85/TakeOrder.lean#L53) | entry |
| `R85.Parcel.sum_prizes` | [TakeOrder.lean L28](../formal/RP/SF85/TakeOrder.lean#L28) | additional |
| `R85.Parcel.sum_offers` | [AllRoots.lean L33](../formal/RP/SF85/AllRoots.lean#L33) | entry |
| `R85.Parcel.Denied.groups` | [RootJoint.lean L23](../formal/RP/SF85/RootJoint.lean#L23) | entry |

<a id="lem-transport"></a>

## Lemma 13. Common edge capacities

Page [24](../paper.pdf#page=24), [source line 1950](../paper.tex#L1950).

The simultaneous transfer uses a single capacity per original edge. Restrict it to unselected rows and the owner tree. Row totals are preserved. For nonnegative thresholds the two upper bounds follow from bounded_all and bounded_small using the initial price cap, the window bound and p plus epsilon at most one. The endpoint estimate is a real distance estimate. return_to_base is the separate connectivity assertion for each arm in the enlarged material.

The capacity assignment depends on the comparison and is never requested as part of an input.

| Lean theorem | Source | Axiom query |
| --- | --- | --- |
| `R85.Era.Docket.weighted_cuts` | [SharedWindow.lean L38](../formal/RP/SF85/SharedWindow.lean#L38) | entry |
| `R85.Convey.distribute` | [TokensBack.lean L83](../formal/RP/SF85/TokensBack.lean#L83) | entry |
| `R85.Era.Docket.possible` | [SharedWindow.lean L59](../formal/RP/SF85/SharedWindow.lean#L59) | entry |
| `R85.Era.Docket.actual_edge` | [SharedWindow.lean L65](../formal/RP/SF85/SharedWindow.lean#L65) | entry |
| `R85.Era.Docket.bounded_all` | [SharedWindow.lean L77](../formal/RP/SF85/SharedWindow.lean#L77) | entry |
| `R85.Era.Docket.bounded_small` | [SharedWindow.lean L84](../formal/RP/SF85/SharedWindow.lean#L84) | entry |
| `R85.Era.Docket.cash_nn` | [Credited.lean L31](../formal/RP/SF85/Credited.lean#L31) | additional |
| `R85.Era.Docket.cash_full` | [Credited.lean L45](../formal/RP/SF85/Credited.lean#L45) | entry |
| `R85.Era.Docket.cash_limit` | [Credited.lean L50](../formal/RP/SF85/Credited.lean#L50) | entry |
| `R85.Era.Docket.endpoint` | [Credited.lean L89](../formal/RP/SF85/Credited.lean#L89) | entry |
| `R85.Era.Docket.return_to_base` | [Credited.lean L102](../formal/RP/SF85/Credited.lean#L102) | entry |

<a id="lem-send"></a>

## Lemma 14. Realization

Page [28](../paper.pdf#page=28), [source line 2213](../paper.tex#L2213).

Use the multi-name packet version. A call starts pinned and each previously claimed packet already has its prescribed material. Advance accounts for the decrease in the number of anchor components. The window and surcharge hypotheses come from the price construction. Early and final delivery use the same physical prefix, with original indices united and each claim made only once. dispatch_ok gives the simultaneous task budget.

The costed dispatch and timed lane include shortcut tests, recomputation of a witness from the stored table and actual lower calls. This does not assert that arbitrary price tables can be executed.

| Lean theorem | Source | Axiom query |
| --- | --- | --- |
| `R85.Parcel.Cord.account` | [MultiDecode.lean L79](../formal/RP/SF85/MultiDecode.lean#L79) | additional |
| `R85.Parcel.window_delivery` | [MultiWindow.lean L52](../formal/RP/SF85/MultiWindow.lean#L52) | additional |
| `R85.Parcel.Deliver.early` | [MultiEarly.lean L80](../formal/RP/SF85/MultiEarly.lean#L80) | additional |
| `R85.Parcel.post` | [MultiPanel.lean L80](../formal/RP/SF85/MultiPanel.lean#L80) | entry |
| `R85.Parcel.Dispatch.fulfill_ok` | [CostItem.lean L55](../formal/RP/SF85/CostItem.lean#L55) | additional |
| `R85.Parcel.Dispatch.panel_ok` | [CostPanel.lean L50](../formal/RP/SF85/CostPanel.lean#L50) | additional |
| `R85.Parcel.Dispatch.attempt_ok` | [RouteMove.lean L78](../formal/RP/SF85/RouteMove.lean#L78) | additional |
| `R85.Parcel.Dispatch.route_run` | [RouteRun.lean L25](../formal/RP/SF85/RouteRun.lean#L25) | additional |
| `R85.Parcel.Dispatch.alert_ok` | [ShipAlert.lean L58](../formal/RP/SF85/ShipAlert.lean#L58) | additional |
| `R85.Parcel.Dispatch.dispatch_ok` | [ShipOutput.lean L49](../formal/RP/SF85/ShipOutput.lean#L49) | entry |
| `Tempo.Joint.Lane.resolve` | [SyncLaunch.lean L390](../formal/RP/Tempo/SyncLaunch.lean#L390) | entry |
| `Tempo.Joint.Lane.delivery` | [SyncLaunch.lean L642](../formal/RP/Tempo/SyncLaunch.lean#L642) | entry |

<a id="lem-density"></a>

## Lemma 15. Local concentration

Page [34](../paper.pdf#page=34), [source line 2730](../paper.tex#L2730).

new_density advances a bound on the selected scales and visible cost in a rack of forests when newly activated rows are adjoined. Start with the empty active set. The powerLoad and inflation recurrences and the inclusion of larger layers give the displayed constants after the fixed number of rounds. The radius is enlarged before multiplying the cost. The statement concerns the selected forest and the indicated band levels only.

A comparison inequality. The timed algorithm uses stored price tables, without computing the minimizing auxiliary forests.

| Lean theorem | Source | Axiom query |
| --- | --- | --- |
| `R85.Net.density_empty` | [Density.lean L51](../formal/RP/SF85/Density.lean#L51) | additional |
| `R85.Net.Source.new_density` | [Density.lean L72](../formal/RP/SF85/Density.lean#L72) | entry |
| `R85.Net.Tower.screen` | [RateTower.lean L77](../formal/RP/SF85/RateTower.lean#L77) | additional |
| `R85.Net.Source.Record.until_stop` | [CampaignFinish.lean L52](../formal/RP/SF85/CampaignFinish.lean#L52) | entry |
| `R85.Net.Source.launch` | [CampaignFinish.lean L68](../formal/RP/SF85/CampaignFinish.lean#L68) | additional |
| `R85.Net.Tower.budget` | [CloseCount.lean L30](../formal/RP/SF85/CloseCount.lean#L30) | entry |
| `R85.Net.Tower.final_job` | [FullSum.lean L50](../formal/RP/SF85/FullSum.lean#L50) | entry |

<a id="lem-rates"></a>

## Lemma 16. Response rule

Page [39](../paper.pdf#page=39), [source line 3129](../paper.tex#L3129).

At positive exposure with the stated price and status conditions, the rate is that of the corresponding split tree and interpolated segment. The closed and absent cases fix the effective pressure. read_all uses every certified subtree. The range, zero-denominator convention and the zero-money adjustment are included. The endpoint checks, concavity and transfer to the exact parameters establish the inequalities for every permitted rational value.

The six trees and all their coefficients are fixed data. The list of prices varies with the graph. The formal time analysis charges the evaluation on each reached entry, not the generation of the proof certificate.

| Lean theorem | Source | Axiom query |
| --- | --- | --- |
| `Rates.read_all` | [Resolve.lean L15](../formal/RP/Receipt/Resolve.lean#L15) | entry |
| `Rates.supply` | [Resolve.lean L28](../formal/RP/Receipt/Resolve.lean#L28) | entry |
| `Rates.ratio_spec` | [Resolve.lean L51](../formal/RP/Receipt/Resolve.lean#L51) | entry |
| `Rates.table` | [Resolve.lean L66](../formal/RP/Receipt/Resolve.lean#L66) | entry |
| `Rates.Window.cut_test` | [NoMoney.lean L14](../formal/RP/Receipt/NoMoney.lean#L14) | entry |
| `Rates.valid` | [NoMoney.lean L36](../formal/RP/Receipt/NoMoney.lean#L36) | entry |
| `Rates.inequalities` | [NoMoney.lean L44](../formal/RP/Receipt/NoMoney.lean#L44) | entry |
| `Tempo.Joint.AuctionTime.raiseRate` | [SyncRow.lean L441](../formal/RP/Tempo/SyncRow.lean#L441) | entry |

<a id="lem-partition"></a>

## Lemma 17. Loss in separating meetings

Page [43](../paper.pdf#page=43), [source line 3386](../paper.tex#L3386).

Apply the width-two condition in the current scene to the requested pair relation. The exception estimate is on whole exposed words. The weighted fence and lifetime rescaling give the bounded partition and its single global loss allowance. Only known two-owner requests with the required edge are covered. A different witnessing meeting cannot collect the same word twice.

The partition certifies comparison revenue and is not computed from the unknown optimum.

| Lean theorem | Source | Axiom query |
| --- | --- | --- |
| `R85.Clusters.Fan.divide` | [Peel.lean L40](../formal/RP/SF85/Peel.lean#L40) | entry |
| `R85.Clusters.Fan.weighted` | [BucketWeight.lean L12](../formal/RP/SF85/BucketWeight.lean#L12) | entry |
| `R85.Era.Season.rescale` | [SizedGroups.lean L31](../formal/RP/SF85/SizedGroups.lean#L31) | entry |
| `R85.Era.Season.Scene.budget_for` | [ThinTransfer.lean L31](../formal/RP/SF85/ThinTransfer.lean#L31) | entry |
| `R85.Era.Season.Scene.for_thin` | [ThinTransfer.lean L43](../formal/RP/SF85/ThinTransfer.lean#L43) | entry |
| `R85.Era.Season.Tracks.extra_thin` | [ProtectedArc.lean L78](../formal/RP/SF85/ProtectedArc.lean#L78) | entry |
| `R85.Era.Season.Scene.Board.enough_slots` | [MatchedSlots.lean L61](../formal/RP/SF85/MatchedSlots.lean#L61) | entry |

The program-level statements use formal encodings. They make no claim about the time to parse a free-form text file or to optimize an LP. Results about the internal calculations are used at the feasibility, nonnegativity, membership and scale hypotheses established at their call sites. The reference values in the introduction are attributed to their cited papers. No external paper is used as a checked Lean axiom.
