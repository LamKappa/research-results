# From the manuscript to Lean

**Steiner Forest · proof inputs v3 · manuscript locations v4 · AI research candidate**

The map covers three main theorems, three propositions and twenty lemmas. Start with [A](#thm-forest), [B](#thm-random) and [C](#thm-resources). The [verification record](../verification.md) describes the checks and their limits. The [machine-readable map](claims.json) fixes the manuscript and proof inputs. The [declaration index](declarations.json) and [axiom replies](axioms.json) include the broader set of queries.

Each statement uses several declarations. A joint entry combines model-specific results for the same outputs. A chain points to the lemmas and bridge statements that establish the claim in its stated setting. Some proofs use a finite sum for an integral of a step function, or a general statement specialized by the listed definitions. The map includes the supporting definitions where helpful. It does not identify every intermediate line of exposition with a single Lean command.

The public lists, prices, choices, prefixes and forests are defined from the given instance. The comparison forest is a variable of the proof. The additional order-selection bounds apply before any batch or seed is chosen. In particular, the deletion result for this edition uses the original measured rows with the new receipt vector.

## thm-forest

**Theorem A. Deterministic forest and linear program.** [PDF page 5](../paper.pdf#page=5) · [TeX line 203](../paper.tex#L203)

The input is an indexed list of nonnegative rational edges and an indexed list of mandatory pairs. The projection fixes all original incidence coordinates of every feasible set. On feasible inputs both real minima have rational witnesses. The ordinary bound, the generated LP, integer optimum and the cost of the actual returned forest occur in a single chain with coefficient 33567/20000. On infeasible inputs the answer is empty in the option type and the LP is infeasible. The ordinary cut bound is compared in value.

The graph-only joint program computes the answer and this LP. Neither an optimal point nor a reference partition is supplied to the program. See C for execution. Sparse support drops only unused ambient identifiers. Free components appear in the root support equations and all original edge coordinates remain available.

- [`R67.Input.Sparse.complete`](../formal/RP/SF167/Ratio.lean#L30)
- [`R67.Input.Sparse.guarantee`](../formal/RP/SF167/Ratio.lean#L9) · definition
- [`R67.Input.Sparse.solve`](../formal/RP/SF167/Sparse.lean#L10) · definition
- [`R67.Input.Sparse.program`](../formal/RP/SF167/Sparse.lean#L13) · definition
- [`R67.Orders.uniform`](../formal/RP/SF167/GeneralGraph.lean#L21)
- [`R67.Orders.valid`](../formal/RP/SF167/GeneralGraph.lean#L18)
- [`R67.Matrix.complete`](../formal/RP/SF167/CellTree.lean#L71)
- [`R67.Matrix.sound`](../formal/RP/SF167/CellTree.lean#L59)
- [`Tempo.Report.correct`](../formal/RP/SF167/InterfaceData.lean#L119)
- [`Tempo.Report.quality`](../formal/RP/SF167/InterfaceData.lean#L104) · definition
- [`Tempo.Joint.one_run`](../formal/RP/SF167/SyncFinal.lean#L60)
- [`R67.Input.Sparse.optimal_values`](../formal/RP/SF167/Sparse.lean#L15)
- [`R67.Input.Sparse.approximation`](../formal/RP/SF167/Sparse.lean#L32)
- [`R67.Input.Sparse.valid_for_all`](../formal/RP/SF167/Sparse.lean#L39)
- [`R67.Input.Sparse.genuine`](../formal/RP/SF167/Sparse.lean#L43)
- [`R67.Input.Sparse.impossible`](../formal/RP/SF167/Sparse.lean#L46)
- [`R67.Input.Instance.point_count`](../formal/RP/SF167/Support.lean#L22)
- [`R67.Input.Instance.same_walk`](../formal/RP/SF167/Support.lean#L54)
- [`R67.Input.Instance.same_opt`](../formal/RP/SF167/Support.lean#L79)
- [`R67.Input.Instance.same_ordinary`](../formal/RP/SF167/Support.lean#L105)
- [`R67.Input.Instance.same_bill`](../formal/RP/SF167/Support.lean#L77)
- [`R67.Input.Instance.same_serves`](../formal/RP/SF167/Support.lean#L68)
- [`R67.Input.Instance.same_forest`](../formal/RP/SF167/Support.lean#L73)
- [`R67.Input.Instance.same_capacity`](../formal/RP/SF167/Support.lean#L116)
- [`R67.Solver.take_min`](../formal/RP/SF167/BothOpt.lean#L42)
- [`R67.Solver.initial_all`](../formal/RP/SF167/QuickRows.lean#L30)
- [`R67.Solver.initial_price`](../formal/RP/SF167/QuickRows.lean#L39)
- [`R67.Matrix.supports_eq`](../formal/RP/SF167/FlowRows.lean#L100)
- [`R67.Matrix.control_eq`](../formal/RP/SF167/OfferRows.lean#L54)
- [`R67.Matrix.gate_eq`](../formal/RP/SF167/OfferRows.lean#L68)
- [`R67.Matrix.lifts_all`](../formal/RP/SF167/WrittenLP.lean#L60)
- [`R67.Matrix.sound_real`](../formal/RP/SF167/Projection.lean#L8)
- [`Tempo.Joint.complete`](../formal/RP/SF167/SyncFinal.lean#L71)

## thm-random

**Theorem B. One path of purchases.** [PDF page 5](../paper.pdf#page=5) · [TeX line 235](../paper.tex#L235)

The integer seed interval corresponds bijectively to all Boolean lists of the prescribed length. Every seed returns a feasible original forest on feasible inputs. Its mean is bounded by 33567/20000 times the integer optimum. At zero optimum every seed and the deterministic program give the same forest. The refusal branch holds for all seeds.

The bit count is at most $m(430+8w(N))$. The order cap depends only on list lengths and the number of used identifiers. The charge for a continuation uses the single-order inequality, even when later lists depend on the ticket. See C for the common input and sampling program.

- [`R67.Input.Sparse.complete`](../formal/RP/SF167/Ratio.lean#L30)
- [`R67.Input.Sparse.draw`](../formal/RP/SF167/Sparse.lean#L11) · definition
- [`R67.Input.Sparse.bits`](../formal/RP/SF167/Sparse.lean#L12) · definition
- [`R67.seed_lemma`](../formal/RP/SF167/Scale.lean#L91)
- [`R67.need_width`](../formal/RP/SF167/Scale.lean#L116)
- [`R67.bits_minimal`](../formal/RP/SF167/Dyadic.lean#L35)
- [`R67.tickets_polynomial`](../formal/RP/SF167/Dyadic.lean#L40)
- [`R67.locate_spec`](../formal/RP/SF167/Dyadic.lean#L74)
- [`R67.Solver.per_seed`](../formal/RP/SF167/Sample.lean#L25)
- [`Tempo.Source.allSeeds`](../formal/RP/SF167/SyncCoins.lean#L50) · definition
- [`Tempo.Joint.seedCount`](../formal/RP/SF167/SyncFinal.lean#L51)
- [`Tempo.Joint.complete`](../formal/RP/SF167/SyncFinal.lean#L71)
- [`R67.Input.Sparse.impossible`](../formal/RP/SF167/Sparse.lean#L46)
- [`R67.Input.Sparse.zero`](../formal/RP/SF167/Sparse.lean#L68)
- [`R67.Input.Sparse.always`](../formal/RP/SF167/Sparse.lean#L55)
- [`R67.Input.Sparse.expected`](../formal/RP/SF167/Sparse.lean#L62)
- [`R67.Input.Sparse.budget`](../formal/RP/SF167/Sparse.lean#L81)
- [`Tempo.Source.Toss.requested`](../formal/RP/SF167/InterfaceData.lean#L75)
- [`Tempo.Source.Toss.expected`](../formal/RP/SF167/InterfaceData.lean#L79)
- [`Tempo.Joint.drawing`](../formal/RP/SF167/SyncFinal.lean#L55)
- [`Tempo.Joint.Given.sample`](../formal/RP/SF167/SyncRandom.lean#L81)
- [`Tempo.Source.little`](../formal/RP/SF167/SyncCoins.lean#L26)
- [`Tempo.Source.roundTrip`](../formal/RP/SF167/SyncCoins.lean#L42)
- [`R67.Program.expected`](../formal/RP/SF167/Random.lean#L132)
- [`R67.Lottery.identity`](../formal/RP/SF167/CoinRead.lean#L43)
- [`R67.Solver.sampling`](../formal/RP/SF167/Sample.lean#L34)
- [`R67.Orders.size`](../formal/RP/SF167/Orders.lean#L11)
- [`R67.Menu.rounded_bound`](../formal/RP/SF167/Dyadic.lean#L221)

## thm-resources

**Theorem C. Programs, time and output size.** [PDF page 5](../paper.pdf#page=5) · [TeX line 246](../paper.tex#L246)

Fixed programs are quantified before the input. One graph-only computation produces the deterministic answer, the LP and the required number of bits. Another consumes the graph and the specified bits. The same trace satisfies both charges. The bit simulation uses five stacks, with a separate program that writes the actual LP stream. For known edge and demand counts the stream is self-delimiting.

Cell and control charges are polynomial in list sizes. Limb charges and intermediate digit bounds are polynomial in the binary size parameters. The bit implementation includes reading and writing. The LP has a quadratic row bound and quartic constraint term bound in N. Its separate stream has length O(N⁴(B+N)). The existential implementation theorem is for the formal syntax and valid encodings. The feasibility of expanding the fixed constants on current hardware is outside the claim.

- [`Tempo.Joint.complete`](../formal/RP/SF167/SyncFinal.lean#L71)
- [`Tempo.Joint.Operational`](../formal/RP/SF167/SyncFinal.lean#L7) · definition
- [`Tempo.Joint.bundle`](../formal/RP/SF167/SyncFinal.lean#L59) · definition
- [`Tempo.Joint.Executes`](../formal/RP/SF167/SyncBoth.lean#L29) · structure
- [`Tempo.Joint.common`](../formal/RP/SF167/SyncResults.lean#L59)
- [`Tempo.Report.whole`](../formal/RP/SF167/Complete.lean#L31)
- [`Tempo.Report.Executes`](../formal/RP/SF167/Complete.lean#L16) · structure
- [`Tempo.Source.Sheet.supply`](../formal/RP/SF167/TimeOriginal.lean#L14) · definition
- [`Tempo.Joint.Public.shop`](../formal/RP/SF167/MarketTime.lean#L127)
- [`Tempo.Joint.Accessible.run`](../formal/RP/SF167/ActualSales.lean#L41)
- [`Tempo.Joint.Priced.choose`](../formal/RP/SF167/TablePrice.lean#L81)
- [`Tempo.Joint.Priced.response`](../formal/RP/SF167/PriceQuery.lean#L47)
- [`Tempo.Joint.Public.rankSale`](../formal/RP/SF167/SaleTime.lean#L66)
- [`Tempo.Joint.Given.liftMenu`](../formal/RP/SF167/SimpleMenu.lean#L41)
- [`Tempo.Joint.Ready.priceTree`](../formal/RP/SF167/TablePrice.lean#L15)
- [`R67.Closure.exact`](../formal/RP/SF167/MinimumClosure.lean#L99)
- [`R67.Closure.terminal`](../formal/RP/SF167/Fuel.lean#L85)
- [`R67.Price.Board.intended`](../formal/RP/SF167/MinimalChoice.lean#L93)
- [`R67.Lift.compact_same`](../formal/RP/SF167/Saturation.lean#L49)
- [`R67.Sweep.bound`](../formal/RP/SF167/Limits.lean#L36) · opaque definition with a checked value
- [`R67.Sweep.value_preserved`](../formal/RP/SF167/Limits.lean#L42)
- [`R67.Input.Sparse.encode`](../formal/RP/SF167/Wire.lean#L81) · definition
- [`R67.Wire.table`](../formal/RP/SF167/Wire.lean#L9) · definition
- [`R67.Wire.faithful`](../formal/RP/SF167/Wire.lean#L39)
- [`R67.Input.Sparse.shape`](../formal/RP/SF167/Sparse.lean#L97)
- [`R67.Wire.volume_bound`](../formal/RP/SF167/Envelope.lean#L50)
- [`Tempo.Joint.one_run`](../formal/RP/SF167/SyncFinal.lean#L60)
- [`Tempo.Joint.drawing`](../formal/RP/SF167/SyncFinal.lean#L55)
- [`Tempo.Joint.Trace.accounts`](../formal/RP/SF167/SyncBill.lean#L54)
- [`Tempo.Joint.same_program`](../formal/RP/SF167/SyncBoth.lean#L41)
- [`Tempo.Joint.bounded_record`](../formal/RP/SF167/SyncBoth.lean#L17)
- [`Tempo.Joint.Arithmetic.computes`](../formal/RP/SF167/SyncRead.lean#L84)
- [`Tempo.Bin.compiled`](../formal/RP/Tempo/Compiler.lean#L25)
- [`Tempo.Stack.stack_transfer`](../formal/RP/Tempo/Five.lean#L15)
- [`Tempo.Stack.single_output`](../formal/RP/Tempo/Five.lean#L38)
- [`Tempo.Joint.Strong.lowered`](../formal/RP/SF167/SyncFinal.lean#L20)
- [`Tempo.Source.Sheet.read_unique`](../formal/RP/SF167/InterfaceData.lean#L10)
- [`Tempo.Joint.Given.control`](../formal/RP/SF167/SyncFile.lean#L347)
- [`Tempo.Joint.Given.linear`](../formal/RP/SF167/SyncFile.lean#L432)
- [`Tempo.Write.exact`](../formal/RP/SF167/WriteData.lean#L148)
- [`Tempo.Stack.raw`](../formal/RP/SF167/RawBits.lean#L38)
- [`Tempo.Source.Sheet.print`](../formal/RP/SF167/SyncResults.lean#L94)
- [`R67.Input.Sparse.printed`](../formal/RP/SF167/Sparse.lean#L116)
- [`R67.Input.Sparse.all_coefficients`](../formal/RP/SF167/ExplicitSize.lean#L70)
- [`R67.Input.Sparse.distinct`](../formal/RP/SF167/Wire.lean#L83)
- [`R67.Input.Sparse.storage`](../formal/RP/SF167/Envelope.lean#L84)
- [`R67.Wire.table_sep`](../formal/RP/SF167/Wire.lean#L32)

## prop-common

**Proposition 1. Common comparison.** [PDF page 8](../paper.pdf#page=8) · [TeX line 499](../paper.tex#L499)

Fix the history and the public orders. For each minimal completion the stopping and purchase inequalities use the same groups. A single refund vector precedes all batch choices. The residual set is dominated by the comparison set after removal of the prefix and the bought edges. Zero-volume histories have the empty order list.

The numeric reply theorem is used through all_paid, with the concrete certified atlas, the proved bounds on the settings and the ordered list of all edges. This discharges the conditional market interface. The current proof uses actual_removal on the original measured claims.

- [`R67.Orders.valid`](../formal/RP/SF167/GeneralGraph.lean#L18)
- [`R67.Orders.uniform`](../formal/RP/SF167/GeneralGraph.lean#L21)
- [`R67.Price.Tables.certified`](../formal/RP/SF167/PriceTable.lean#L1492) · definition
- [`R67.Net.outcomes`](../formal/RP/SF167/Ordered.lean#L74)
- [`R67.Pricing.Response.ledger`](../formal/RP/SF167/Tender.lean#L121)
- [`R67.Pricing.Response.ready`](../formal/RP/SF167/Tender.lean#L133)
- [`R67.Era.Season.Scene.admissible`](../formal/RP/SF167/Sizing.lean#L25)
- [`R67.Era.Season.Scene.proper`](../formal/RP/SF167/ActualPanel.lean#L55)
- [`R67.Era.Season.Scene.all_paid`](../formal/RP/SF167/MixedLedger.lean#L88)
- [`R67.Era.Season.Scene.front_valid`](../formal/RP/SF167/ActualPanel.lean#L74)
- [`R67.Era.actual_removal`](../formal/RP/SF167/AutomaticRefund.lean#L60)
- [`R67.Net.Track.levels_ok`](../formal/RP/SF167/TrackStage.lean#L67)
- [`R67.Net.book_ready`](../formal/RP/SF167/Ordered.lean#L27)
- [`R67.Net.ordered_valid`](../formal/RP/SF167/Ordered.lean#L62)
- [`R67.Market.Posted.receipt`](../formal/RP/SF167/Postings.lean#L16)
- [`R67.Bid.noticed`](../formal/RP/SF167/Bids.lean#L49)
- [`R67.Bid.seen_cost`](../formal/RP/SF167/Bids.lean#L55)
- [`R67.Net.y_cover`](../formal/RP/SF167/Cuts.lean#L111)
- [`Tempo.Joint.Public.upper`](../formal/RP/SF167/SyncProposal.lean#L766)
- [`Tempo.Joint.Given.row`](../formal/RP/SF167/FrontTime.lean#L83)

## lem-round

**Lemma 2. Simultaneous rounding.** [PDF page 9](../paper.pdf#page=9) · [TeX line 573](../paper.tex#L573)

The estimator is affine in each coordinate. The public choice works for every admissible refund vector and every allowed collection of residual costs simultaneously. Interference is directed and charged on occurrences. The purchase is the union of edge identifiers.

The sparse evaluator has the same estimator on positive signatures. The slot comparison uses the common cap M times exposure. Each slot has a fixed index even when its purchase is empty.

- [`R67.Orders.same_menu`](../formal/RP/SF167/SparsePack.lean#L47)
- [`R67.Orders.exact_schedule`](../formal/RP/SF167/SparsePack.lean#L56)
- [`R67.Pack.universal`](../formal/RP/SF167/UniformBound.lean#L44)
- [`R67.Pack.point_bill`](../formal/RP/SF167/Compression.lean#L163)
- [`R67.Pack.point_conflict`](../formal/RP/SF167/Compression.lean#L171)
- [`R67.Pack.refund_error`](../formal/RP/SF167/Compression.lean#L212)
- [`R67.Orders.exact_objective`](../formal/RP/SF167/SparsePack.lean#L18)
- [`R67.Jobs.same`](../formal/RP/SF167/Rolling.lean#L41)
- [`R67.Market.PublicRows.slot`](../formal/RP/SF167/Execution.lean#L58)

## lem-descent

**Lemma 3. Descent.** [PDF page 10](../paper.pdf#page=10) · [TeX line 638](../paper.tex#L638)

The one-step drift uses the same scalar in the two inequalities. The minimum of the options pays the weighted average bound with the residual excess and also works when T vanishes.

The numeric lemma proves the rational margin. The descent depth removes all the initial excess. For the generated LP the child variables satisfy the same hypotheses as the integral comparison.

- [`R67.Market.PublicRows.drift`](../formal/RP/SF167/Execution.lean#L79)
- [`R67.Pack.numeric`](../formal/RP/SF167/UniformBound.lean#L60)
- [`R67.Outcomes.step`](../formal/RP/SF167/Node.lean#L27)
- [`R67.overhang_end`](../formal/RP/SF167/Node.lean#L68)
- [`R67.Program.cost`](../formal/RP/SF167/Deterministic.lean#L82)
- [`R67.Program.cost_at_depth`](../formal/RP/SF167/Deterministic.lean#L97)

## lem-replay

**Lemma 4. Replay.** [PDF page 12](../paper.pdf#page=12) · [TeX line 759](../paper.tex#L759)

The trial may use temporary pairs. Their cost pays for actual tight edges in the specified order. The completion serves the original demands and keeps the actual union price.

Trial cost and physical cost are different objects. Zero-cost and already purchased edges need no new payment.

- [`R67.Net.replay_result`](../formal/RP/SF167/Replay.lean#L82)
- [`R67.Net.ordinaryUpper`](../formal/RP/SF167/Replay.lean#L104)
- [`R67.Net.trial_delivery`](../formal/RP/SF167/TrialReplay.lean#L70)
- [`R67.Net.Track.read_ok`](../formal/RP/SF167/TrackLeaders.lean#L42)

## lem-identity

**Lemma 5. Group identity.** [PDF page 13](../paper.pdf#page=13) · [TeX line 829](../paper.tex#L829)

The links at mergers identify the history groups. At any positive interval all participants in one block belong to a common live group. The group quantity is twice the integrated count and is bounded by ordinary growth.

The comparison depends on the chosen minimal completion. The representative links are used in this comparison and give no free physical edges.

- [`R67.Net.group_volume`](../formal/RP/SF167/Groups.lean#L50)
- [`R67.Net.comparison_trial`](../formal/RP/SF167/ComparisonFee.lean#L70)
- [`R67.Net.original_trial`](../formal/RP/SF167/ComparisonFee.lean#L36)
- [`R67.Net.group_price`](../formal/RP/SF167/ComparisonFee.lean#L13)
- [`R67.Net.group_rank`](../formal/RP/SF167/Groups.lean#L59)
- [`R67.Clock.build`](../formal/RP/SF167/RecordClock.lean#L59)
- [`R67.Era.chamber_group`](../formal/RP/SF167/Cohort.lean#L33)
- [`R67.Era.total_ages`](../formal/RP/SF167/TrafficBill.lean#L64)

## lem-prices

**Lemma 6. Simultaneous prices.** [PDF page 14](../paper.pdf#page=14) · [TeX line 917](../paper.tex#L917)

The sum of the individual vertex prices is at least the stated lower bound. The prices certify a replacement for each feasible proposed connection. Excess components of the old trial are removed under the same rules as in the stopping procedure.

The indexed choices in the forest calculation and the subsequent stopping search are justified separately. The algorithm does not enumerate hidden comparison labels.

- [`R67.Net.stable_exchange`](../formal/RP/SF167/StableExchange.lean#L26)
- [`R67.Net.Track.price_ok`](../formal/RP/SF167/TrackPrice.lean#L60)
- [`R67.Net.prices_total`](../formal/RP/SF167/TreeOffer.lean#L74)
- [`R67.Net.Anchored.prune_opt`](../formal/RP/SF167/AnchorProgram.lean#L73)
- [`R67.Net.Anchored.exchange`](../formal/RP/SF167/AnchorExchange.lean#L78)
- [`R67.Net.Track.change_ok`](../formal/RP/SF167/TrackSwap.lean#L31)
- [`Tempo.Joint.Given.salesPrice`](../formal/RP/SF167/SyncGraph.lean#L433)
- [`Tempo.Joint.Given.settle`](../formal/RP/SF167/SyncGraph.lean#L800)

## lem-scanner

**Lemma 7. Search without a prescribed root.** [PDF page 15](../paper.pdf#page=15) · [TeX line 1061](../paper.tex#L1061)

The finite scan either returns an actual profitable connection or bounds all trees on the remaining claims. It accounts for the largest claim only once.

The shifted tables operate on a finite list of nonempty levels. The program proof includes unsuccessful tests and delivery of real edge witnesses.

- [`R67.Net.Band.Desk.trial_ok`](../formal/RP/SF167/DeskScanner.lean#L39)
- [`R67.Net.Band.Desk.blank`](../formal/RP/SF167/DeskScanner.lean#L78)
- [`R67.Net.Band.Desk.verified`](../formal/RP/SF167/DeskScanner.lean#L93)
- [`R67.Net.Band.Covered.all`](../formal/RP/SF167/BandGuarantee.lean#L43)
- [`R67.Net.Band.band_separation`](../formal/RP/SF167/BandGuarantee.lean#L69)
- [`R67.Net.Collection.found_gain`](../formal/RP/SF167/FindGain.lean#L83)
- [`Tempo.Joint.Given.bandChart`](../formal/RP/SF167/SyncProposal.lean#L596)
- [`Tempo.Joint.Given.reader`](../formal/RP/SF167/SyncProposal.lean#L642)

## lem-delete

**Lemma 8. Deletion test.** [PDF page 19](../paper.pdf#page=19) · [TeX line 1324](../paper.tex#L1324)

Every closed separating cut of a failed completion would be a nonzero combination of removed labels annihilated by the purchase. The original walk semantics makes this impossible. Surviving order claims are jointly distinguished by the batch.

The measurement need only be injective on the span in question. Realization uses the prefix and the actual set of bought edges.

- [`R67.Badge.group`](../formal/RP/SF167/BadgeJoin.lean#L61)
- [`R67.Bid.noticed`](../formal/RP/SF167/Bids.lean#L49)
- [`R67.Net.retire`](../formal/RP/SF167/Parity.lean#L122)
- [`R67.Net.routes_of_completion`](../formal/RP/SF167/Parity.lean#L63)
- [`R67.Net.mask_orthogonal`](../formal/RP/SF167/Parity.lean#L97)
- [`R67.Port.on_attachments`](../formal/RP/SF167/PortMasks.lean#L84)

## lem-lift

**Lemma 9. Pricing a binary space.** [PDF page 20](../paper.pdf#page=20) · [TeX line 1394](../paper.tex#L1394)

For generators from the ordinary signatures the lifted graph has at most eight states over a vertex. At most three disagreements and at most twelve pairs of lifted vertices suffice. The projected edges are charged by original index. Combining the price comparison with detection gives optimality, including dependent generators.

The executable link scan preserves every test of the full mask family. The hidden comparison has no bound on the number of names involved. Enumeration, reachability, prices and tie choices are included.

- [`R67.Lift.sound`](../formal/RP/SF167/RankMenu.lean#L41)
- [`R67.Lift.complete`](../formal/RP/SF167/RankMenu.lean#L47)
- [`R67.Lift.offers_exact`](../formal/RP/SF167/RankMenu.lean#L65)
- [`R67.Lift.restored`](../formal/RP/SF167/LiftPay.lean#L72)
- [`R67.Lift.supply_cost`](../formal/RP/SF167/LiftPay.lean#L62)
- [`R67.Lift.detection_iff`](../formal/RP/SF167/RankMenu.lean#L58)
- [`R67.Lift.cheapest`](../formal/RP/SF167/RealQuote.lean#L43)
- [`R67.Lift.rejected`](../formal/RP/SF167/RealQuote.lean#L54)
- [`R67.Cycles.represented`](../formal/RP/SF167/MaskList.lean#L53)
- [`R67.Cycles.certified`](../formal/RP/SF167/CyclePaths.lean#L70)
- [`R67.Cycles.no_response`](../formal/RP/SF167/MaskList.lean#L63)
- [`R67.Cycles.same_test`](../formal/RP/SF167/MaskList.lean#L85)
- [`R67.Cycles.covers`](../formal/RP/SF167/MaskList.lean#L92)
- [`R67.Cycles.masks_short`](../formal/RP/SF167/MaskList.lean#L102)
- [`R67.Lift.compact_same`](../formal/RP/SF167/Saturation.lean#L49)
- [`R67.Pricing.rank_menu`](../formal/RP/SF167/RankSale.lean#L43)
- [`R67.Pricing.rank_hit`](../formal/RP/SF167/Saturation.lean#L71)
- [`R67.Pricing.rank_miss`](../formal/RP/SF167/Saturation.lean#L87)
- [`R67.Era.Season.Scene.rank_bound`](../formal/RP/SF167/ActualPanel.lean#L44)
- [`Tempo.Joint.Given.liftMenu`](../formal/RP/SF167/SimpleMenu.lean#L41)
- [`Tempo.Joint.Public.rankMenu`](../formal/RP/SF167/SimpleMenu.lean#L50)
- [`Tempo.Joint.Public.rankSale`](../formal/RP/SF167/SaleTime.lean#L66)

## lem-lists

**Lemma 10. Simultaneous lists.** [PDF page 21](../paper.pdf#page=21) · [TeX line 1524](../paper.tex#L1524)

For every subfamily of retained rows, the lists held by that subfamily alone distinguish its span. The tables have equal weights and the omission bound holds for each displayed row. The auxiliary copies enter only in constructing lists.

The finite degree and inverse error are fixed parameters of the list routine. The time proof is distinct from the weighted degree reduction. The graph application fixes the precision independently of the input.

- [`R67.Badge.submitted`](../formal/RP/SF167/BadgeMenu.lean#L43)
- [`R67.Badge.wanted_exp`](../formal/RP/SF167/BadgeBase.lean#L42)
- [`R67.Badge.protects`](../formal/RP/SF167/BadgeMenu.lean#L9)
- [`Tempo.Matrix.Input.for_rational_error`](../formal/RP/Tempo/Public.lean#L26)
- [`Tickets.all_subsets`](../formal/RP/Ticket/Matrix.lean#L72)
- [`Tickets.fast_equal`](../formal/RP/Ticket/Tape.lean#L78)
- [`Tickets.weighted_correct`](../formal/RP/Ticket/Weighted.lean#L22)
- [`Tickets.schedule_length`](../formal/RP/Ticket/Schedule.lean#L55)
- [`Tickets.schedule_rate`](../formal/RP/Ticket/Schedule.lean#L61)
- [`Tempo.Matrix.Input.valid`](../formal/RP/Tempo/Delivery.lean#L45)
- [`Tempo.Matrix.Input.bit_program`](../formal/RP/Tempo/BitMenu.lean#L45)
- [`Tempo.Matrix.Input.all_tables`](../formal/RP/Tempo/Five.lean#L49)

## prop-reject

**Proposition 11. Price response.** [PDF page 25](../paper.pdf#page=25) · [TeX line 1840](../paper.tex#L1840)

For each minimal completion the same group quantity and refund vector cover every failed price test. A complete table is evaluated before averaging. The error from missing basic rows is integrated over tables and levels. The aggregate test feeds the actual update using internal capped prices.

The one-table error is p times the sum of 183 times epsilon times comparison cost and 14 times missing exposure. It is weakened in the level estimate. The two closure comparisons share one maximizer. The time correction remains signed.

- [`R67.Era.Season.Scene.proper`](../formal/RP/SF167/ActualPanel.lean#L55)
- [`R67.Era.Season.Scene.front_valid`](../formal/RP/SF167/ActualPanel.lean#L74)
- [`R67.Era.Season.Scene.all_paid`](../formal/RP/SF167/MixedLedger.lean#L88)
- [`R67.Era.Season.Scene.actual_spectrum`](../formal/RP/SF167/RealBill.lean#L55)
- [`R67.Era.Season.Scene.tier_bound`](../formal/RP/SF167/WeightedBill.lean#L28)
- [`R67.Era.Season.Scene.bill_bound`](../formal/RP/SF167/WeightedBill.lean#L46)
- [`R67.Era.Season.Scene.levels_eq`](../formal/RP/SF167/ActualPanel.lean#L31)
- [`R67.Era.Season.Scene.sweep_loss`](../formal/RP/SF167/PhysicalMiss.lean#L93)
- [`R67.Era.Season.Scene.total_tax`](../formal/RP/SF167/MissedPositions.lean#L64)
- [`R67.Era.Season.Scene.compare_groups`](../formal/RP/SF167/JointGroups.lean#L42)
- [`R67.Era.Season.Scene.Brief.actual_cost`](../formal/RP/SF167/MixedLedger.lean#L76)
- [`R67.Era.Season.Scene.Brief.all_rows`](../formal/RP/SF167/MixedLedger.lean#L70)
- [`R67.Era.Season.Scene.Brief.high_ledger`](../formal/RP/SF167/BaselinePay.lean#L97)
- [`R67.Era.Season.Scene.Brief.movement`](../formal/RP/SF167/NetTransfer.lean#L58)
- [`R67.Era.Season.Scene.Brief.early_hit`](../formal/RP/SF167/NetTransfer.lean#L40)
- [`R67.Era.Season.Scene.Brief.taxed_bound`](../formal/RP/SF167/TimingErrors.lean#L68)
- [`R67.Era.Season.Scene.Brief.global_cost`](../formal/RP/SF167/JoinedBudget.lean#L70)
- [`R67.Era.Season.Scene.Brief.pure_cost`](../formal/RP/SF167/PureLedger.lean#L102)
- [`R67.Era.Season.Scene.Brief.mixed_cost`](../formal/RP/SF167/MixedLedger.lean#L47)
- [`R67.Era.Season.Scene.Brief.group_cost`](../formal/RP/SF167/GroupLedger.lean#L40)
- [`R67.Era.Season.Scene.Brief.mixed_total`](../formal/RP/SF167/MixedSource.lean#L65)
- [`R67.Era.Season.Scene.Brief.service_all`](../formal/RP/SF167/WidePrices.lean#L81)
- [`R67.Era.Season.Scene.Brief.pair_service`](../formal/RP/SF167/DuoService.lean#L48)
- [`R67.Era.Season.Scene.Brief.three_service`](../formal/RP/SF167/TripleService.lean#L32)
- [`R67.Era.Season.Scene.Brief.eligible_pair`](../formal/RP/SF167/NamedTrigger.lean#L81)
- [`R67.Era.Season.Scene.Brief.good_pair_pay`](../formal/RP/SF167/SeatPay.lean#L77)
- [`R67.Era.booked`](../formal/RP/SF167/AutomaticRefund.lean#L27)
- [`R67.Era.actual_removal`](../formal/RP/SF167/AutomaticRefund.lean#L60)
- [`R67.Era.balanced`](../formal/RP/SF167/SplitRows.lean#L78)
- [`R67.Era.alone_paid`](../formal/RP/SF167/PrivateIncome.lean#L42)
- [`R67.Price.Board.bounded`](../formal/RP/SF167/Transfers.lean#L72)
- [`R67.Price.Board.no_double_charge`](../formal/RP/SF167/Notifications.lean#L91)
- [`R67.Price.Board.intended`](../formal/RP/SF167/MinimalChoice.lean#L93)
- [`R67.Price.Board.paid`](../formal/RP/SF167/PublicRates.lean#L142)
- [`R67.Closure.exact`](../formal/RP/SF167/MinimumClosure.lean#L99)
- [`R67.Parcel.rejected`](../formal/RP/SF167/Quoted.lean#L85)
- [`R67.Pricing.Response.ready`](../formal/RP/SF167/Tender.lean#L133)
- [`R67.Orders.valid`](../formal/RP/SF167/GeneralGraph.lean#L18)
- [`Tempo.Joint.Priced.choose`](../formal/RP/SF167/TablePrice.lean#L81)
- [`Tempo.Joint.Priced.response`](../formal/RP/SF167/PriceQuery.lean#L47)

## lem-compatibility

**Lemma 12. Compatibility of receipts.** [PDF page 27](../paper.pdf#page=27) · [TeX line 2005](../paper.tex#L2005)

For a priority mixed row with a separate double crossing, a first-kind recipient sharing a name must equal a side label. A second-kind recipient cannot share a name.

The compatibility field is discharged using the real owners, the two-position interval and the two simultaneous pure positions.

- [`R67.Era.booked`](../formal/RP/SF167/AutomaticRefund.lean#L27)
- [`R67.Era.same_last`](../formal/RP/SF167/ClosingSide.lean#L55)
- [`R67.Era.pair_avoids`](../formal/RP/SF167/PairPriority.lean#L20)
- [`R67.Era.source_name`](../formal/RP/SF167/VoucherTypes.lean#L83)
- [`R67.Era.pay_iff`](../formal/RP/SF167/VoucherTypes.lean#L49)
- [`R67.Era.receivers_fit`](../formal/RP/SF167/VoucherTypes.lean#L56)
- [`R67.Era.mentions_last`](../formal/RP/SF167/VoucherTypes.lean#L95)
- [`R67.Era.terminal`](../formal/RP/SF167/LaterSolo.lean#L53)
- [`R67.Net.Two.same_pair`](../formal/RP/SF167/TwoCrossings.lean#L78)

## lem-cographic

**Lemma 13. Sparsity.** [PDF page 28](../paper.pdf#page=28) · [TeX line 2055](../paper.tex#L2055)

The cut representations apply to path labels and the laminar public signatures. Rank is taken after quotient and restriction to distinct nonzero classes. Equality of size and rank is an allowed alternative.

The stronger count handles the seven-class contradiction. The marked-row version follows from the rank estimate for a nonempty family. Restricted coordinates in the guard argument use the path representation.

- [`R67.Binary.triple_failure`](../formal/RP/SF167/TwinFree.lean#L25)
- [`R67.Binary.no_dependence`](../formal/RP/SF167/TwinFree.lean#L64)
- [`R67.Net.user_code`](../formal/RP/SF167/Cographic.lean#L145)
- [`R67.Net.class_bound`](../formal/RP/SF167/Cographic.lean#L161)
- [`R67.Hierarchy.code`](../formal/RP/SF167/PublicRank.lean#L15)
- [`R67.Hierarchy.sparse`](../formal/RP/SF167/PublicRank.lean#L25)
- [`R67.Hierarchy.represented`](../formal/RP/SF167/PublicRank.lean#L51)
- [`R67.PotentialCode.sparse`](../formal/RP/SF167/SparseCode.lean#L156)

## lem-deletes

**Lemma 14. Simultaneous deletion.** [PDF page 28](../paper.pdf#page=28) · [TeX line 2092](../paper.tex#L2092)

Given a faithful realized measurement on the surviving claims, the same preassigned refund vector can be paid by deleting material in the present completion. The remaining completion excludes earlier and newly purchased edge indices.

The formal proof uses finite levels for the integral over prices. It separates direct payments, the remaining classes and the disjoint reservations. The chronological compatibility is supplied by the preceding lemma.

- [`R67.Era.actual_removal`](../formal/RP/SF167/AutomaticRefund.lean#L60)
- [`R67.Era.Plan.all`](../formal/RP/SF167/AllRefunds.lean#L19)
- [`R67.Era.booked`](../formal/RP/SF167/AutomaticRefund.lean#L27)
- [`R67.Era.tilt_bounds`](../formal/RP/SF167/AutomaticRefund.lean#L17)
- [`R67.Era.split_budget`](../formal/RP/SF167/VoucherTypes.lean#L61)
- [`R67.Net.Receipts.select`](../formal/RP/SF167/VoucherInvoice.lean#L55)
- [`R67.Net.Receipts.charges`](../formal/RP/SF167/VoucherInvoice.lean#L26)
- [`R67.Net.Receipts.pay_shared`](../formal/RP/SF167/VoucherCuts.lean#L74)
- [`R67.Net.Receipts.twoDescriptions`](../formal/RP/SF167/VoucherSpace.lean#L29)
- [`R67.Net.Receipts.prepaid`](../formal/RP/SF167/VoucherSpace.lean#L76)
- [`R67.Net.Receipts.unraised`](../formal/RP/SF167/VoucherSpace.lean#L96)
- [`R67.Net.Receipts.loads`](../formal/RP/SF167/VoucherLoads.lean#L52)
- [`R67.Net.Receipts.closed_pair`](../formal/RP/SF167/VoucherLoads.lean#L23)
- [`R67.pick_side`](../formal/RP/SF167/Sides.lean#L62)
- [`R67.before_sides`](../formal/RP/SF167/Reserve.lean#L61)
- [`R67.Badge.group`](../formal/RP/SF167/BadgeJoin.lean#L61)

## prop-physical

**Proposition 15. Physical comparison.** [PDF page 30](../paper.pdf#page=30) · [TeX line 2249](../paper.tex#L2249)

For each permissible comparison the same witness sets of optional rows control the additional path union and the unchosen charges. Failure of the strict test bounds the net rewards. Restricting claims to positive net rewards preserves detection. The no-vertex instance has no pivot and no positive occurrence.

The Docket comparison and its clearance step apply to both list types at the indicated rates. Selection by the public closure and selection by the physical comparison have different roles.

- [`R67.Era.Docket.covered_sources`](../formal/RP/SF167/NotTaken.lean#L45)
- [`R67.Era.Docket.through_user`](../formal/RP/SF167/ExposurePay.lean#L128)
- [`R67.Era.Season.Scene.Brief.clearance`](../formal/RP/SF167/EligibleOffer.lean#L66)
- [`R67.Era.Season.Scene.Brief.grouped`](../formal/RP/SF167/LocalPackage.lean#L58)
- [`R67.Era.Docket.all_physical`](../formal/RP/SF167/TrueQuote.lean#L63)
- [`R67.Era.Docket.clearance`](../formal/RP/SF167/TrueQuote.lean#L51)
- [`R67.Era.Docket.underwritten`](../formal/RP/SF167/TrueQuote.lean#L27)
- [`R67.Era.Docket.settlement`](../formal/RP/SF167/HandOff.lean#L64)
- [`R67.Net.Tower.final_job`](../formal/RP/SF167/FullSum.lean#L50)
- [`R67.Net.Folded.print`](../formal/RP/SF167/FullSum.lean#L81)
- [`R67.Parcel.first_sell`](../formal/RP/SF167/ScreenAll.lean#L40)
- [`R67.Parcel.no_sell`](../formal/RP/SF167/ScreenAll.lean#L48)
- [`R67.Parcel.sells_at`](../formal/RP/SF167/Dive.lean#L50)
- [`R67.Parcel.collect`](../formal/RP/SF167/TakeOrder.lean#L56)
- [`R67.Parcel.sum_prizes`](../formal/RP/SF167/TakeOrder.lean#L29)
- [`R67.Parcel.sum_offers`](../formal/RP/SF167/AllRoots.lean#L33)
- [`R67.Parcel.Denied.groups`](../formal/RP/SF167/RootJoint.lean#L23)

## lem-transport

**Lemma 16. Common edge capacities.** [PDF page 31](../paper.pdf#page=31) · [TeX line 2337](../paper.tex#L2337)

The unselected charges are placed simultaneously. The total capacity and the small-row bound apply to the same placement. Proximity to an endpoint of the edge carrying the assigned mass and physical access to installed material are separate obligations. That edge can lie outside the current path union.

The two-crossing case includes an excursion out of and back into a block. Distances are used for the capacity window. Witness paths use actual original edge indices.

- [`R67.Era.Docket.two_or_none`](../formal/RP/SF167/NotTaken.lean#L22)
- [`R67.Era.Docket.enough_units`](../formal/RP/SF167/Receipts.lean#L90)
- [`R67.Era.Docket.split_bill`](../formal/RP/SF167/Receipts.lean#L113)
- [`R67.Era.Docket.weighted_cuts`](../formal/RP/SF167/SharedWindow.lean#L38)
- [`R67.Convey.distribute`](../formal/RP/SF167/TokensBack.lean#L83)
- [`R67.Era.Docket.possible`](../formal/RP/SF167/SharedWindow.lean#L59)
- [`R67.Era.Docket.actual_edge`](../formal/RP/SF167/SharedWindow.lean#L65)
- [`R67.Era.Docket.bounded_all`](../formal/RP/SF167/SharedWindow.lean#L77)
- [`R67.Era.Docket.bounded_small`](../formal/RP/SF167/SharedWindow.lean#L84)
- [`R67.Era.Docket.cash_nn`](../formal/RP/SF167/Credited.lean#L31)
- [`R67.Era.Docket.cash_full`](../formal/RP/SF167/Credited.lean#L45)
- [`R67.Era.Docket.cash_limit`](../formal/RP/SF167/Credited.lean#L50)
- [`R67.Era.Docket.endpoint`](../formal/RP/SF167/Credited.lean#L87)
- [`R67.Era.Docket.return_to_base`](../formal/RP/SF167/Credited.lean#L100)

## lem-send

**Lemma 17. Realization.** [PDF page 35](../paper.pdf#page=35) · [TeX line 2646](../paper.tex#L2646)

Each call starts at a vertex connected to an anchor. The existing optional claims already have the required connections and an anchored representative. Net cost counts newly claimed rewards only once and accounts for the change in anchored components.

The finite memories, early stop and final tasks are covered by the dispatch lemmas, including real path delivery. The fixed claims are supplied by the outer search.

- [`R67.Parcel.Cord.account`](../formal/RP/SF167/MultiDecode.lean#L79)
- [`R67.Parcel.window_delivery`](../formal/RP/SF167/MultiWindow.lean#L52)
- [`R67.Parcel.Deliver.early`](../formal/RP/SF167/MultiEarly.lean#L80)
- [`R67.Parcel.post`](../formal/RP/SF167/MultiPanel.lean#L80)
- [`R67.Parcel.Dispatch.fulfill_ok`](../formal/RP/SF167/CostItem.lean#L55)
- [`R67.Parcel.Dispatch.panel_ok`](../formal/RP/SF167/CostPanel.lean#L50)
- [`R67.Parcel.Dispatch.attempt_ok`](../formal/RP/SF167/RouteMove.lean#L78)
- [`R67.Parcel.Dispatch.route_run`](../formal/RP/SF167/RouteRun.lean#L25)
- [`R67.Parcel.Dispatch.alert_ok`](../formal/RP/SF167/ShipAlert.lean#L58)
- [`R67.Parcel.Dispatch.dispatch_ok`](../formal/RP/SF167/ShipOutput.lean#L49)
- [`Tempo.Joint.Lane.resolve`](../formal/RP/SF167/SyncLaunch.lean#L391)
- [`Tempo.Joint.Lane.delivery`](../formal/RP/SF167/SyncLaunch.lean#L643)

## lem-density

**Lemma 18. Local concentration.** [PDF page 41](../paper.pdf#page=41) · [TeX line 3165](../paper.tex#L3165)

The comparison adds a set of rows when the total scale of its eligible rows is large. The bound follows from the empty case and the recurrences on radius, visible cost and numbers of incidences, applied for a bounded number of activation rounds. The number of distance levels may depend on the instance.

The conclusion concerns the specified comparison forest and local levels. It bounds the number of items the search must retain together.

- [`R67.Net.density_empty`](../formal/RP/SF167/Density.lean#L51)
- [`R67.Net.Source.new_density`](../formal/RP/SF167/Density.lean#L72)
- [`R67.Net.Tower.screen`](../formal/RP/SF167/RateTower.lean#L77)
- [`R67.Net.Source.Record.until_stop`](../formal/RP/SF167/CampaignFinish.lean#L52)
- [`R67.Net.Source.launch`](../formal/RP/SF167/CampaignFinish.lean#L68)
- [`R67.Net.Tower.budget`](../formal/RP/SF167/CloseCount.lean#L30)
- [`R67.Net.Tower.final_job`](../formal/RP/SF167/FullSum.lean#L50)

## lem-rates

**Lemma 19. Response rule.** [PDF page 48](../paper.pdf#page=48) · [TeX line 3700](../paper.tex#L3700)

The closed rational boxes include both sides of split boundaries. The checked leaf inequalities extend to all relevant prices and fractions. Every terminal role that applies to a row uses the same response even when the plan differs. A missing second cap is extended with zero length.

The literal plan and tree data are checked by kernel reduction and composition. At query time a tree traversal gives the public tariff, switch and response. The auxiliary plans are proof witnesses. The formal domain is rational and includes every actual query.

- [`R67.Price.certificate`](../formal/RP/SF167/Certificate.lean#L70)
- [`R67.Price.Tables.certified`](../formal/RP/SF167/PriceTable.lean#L1492) · definition
- [`R67.Price.Table.verify`](../formal/RP/SF167/CoverTable.lean#L15) · definition
- [`R67.Price.Table.enclosure`](../formal/RP/SF167/CoverTable.lean#L20)
- [`R67.Price.check`](../formal/RP/SF167/MixedRules.lean#L74) · definition
- [`R67.Price.leaf_sound`](../formal/RP/SF167/Certificate.lean#L54)
- [`R67.Price.vertices_ok`](../formal/RP/SF167/Vertices.lean#L146)
- [`R67.Price.combine_bound`](../formal/RP/SF167/ConvexPlans.lean#L7)
- [`R67.Price.dominates`](../formal/RP/SF167/ConvexPlans.lean#L113)
- [`R67.Price.early_all`](../formal/RP/SF167/EarlyPrices.lean#L73)
- [`R67.Price.last_inside`](../formal/RP/SF167/PurePrices.lean#L20)
- [`R67.Price.pure_inside`](../formal/RP/SF167/PurePrices.lean#L67)
- [`R67.Price.between_corners`](../formal/RP/SF167/SlopePlanes.lean#L101)
- [`R67.Price.mixed_known`](../formal/RP/SF167/MixedPrices.lean#L83)
- [`R67.Price.mixed_unknown`](../formal/RP/SF167/MixedPrices.lean#L93)
- [`R67.Price.paid_three`](../formal/RP/SF167/Certificate.lean#L10)
- [`R67.Price.paid_large`](../formal/RP/SF167/Certificate.lean#L28)
- [`R67.Price.Stats.forecast`](../formal/RP/SF167/Coupled.lean#L11)
- [`R67.Price.Board.paid`](../formal/RP/SF167/PublicRates.lean#L142)
- [`R67.Price.same_tariff`](../formal/RP/SF167/PublicRates.lean#L44)
- [`Tempo.Joint.Ready.priceLookup`](../formal/RP/SF167/TablePrice.lean#L26)
- [`Tempo.Joint.Priced.response`](../formal/RP/SF167/PriceQuery.lean#L47)

## lem-partition

**Lemma 20. Loss in separating meetings.** [PDF page 51](../paper.pdf#page=51) · [TeX line 3924](../paper.tex#L3924)

The elimination condition uses three later neighbors. For the set of requested known two-owner rows the cost of separation is the exposure of entire rows. Each loss can be assigned once to a pivot in one endpoint budget. It is bounded by six times epsilon times the common cost.

The weighted partition uses bounded later-neighbor sets and a lifetime shift. The application combines the two-track order with one possible later solo owner who is already in the group when another owner closes.

- [`R67.Clusters.Diary.Supplement.size_three`](../formal/RP/SF167/LaterNeighbor.lean#L50)
- [`R67.Clusters.Diary.Supplement.thin_three`](../formal/RP/SF167/LaterNeighbor.lean#L97)
- [`R67.Era.Season.Tracks.sparse_family`](../formal/RP/SF167/Lineage.lean#L88)
- [`R67.Era.Season.Tracks.later_owner`](../formal/RP/SF167/Lineage.lean#L42)
- [`R67.Era.Season.Tracks.propagate`](../formal/RP/SF167/Lineage.lean#L57)
- [`R67.Era.Season.Scene.contacts_needed`](../formal/RP/SF167/JointGroups.lean#L28)
- [`R67.Era.Season.Scene.compare_groups`](../formal/RP/SF167/JointGroups.lean#L42)
- [`R67.Clusters.Fan.divide`](../formal/RP/SF167/Peel.lean#L40)
- [`R67.Clusters.Fan.weighted`](../formal/RP/SF167/BucketWeight.lean#L12)
- [`R67.Era.Season.rescale`](../formal/RP/SF167/SizedGroups.lean#L31)
- [`R67.Era.Season.Scene.budget_for`](../formal/RP/SF167/ThinTransfer.lean#L31)
- [`R67.Era.Season.Scene.for_thin`](../formal/RP/SF167/ThinTransfer.lean#L43)
- [`R67.Era.Season.Tracks.extra_thin`](../formal/RP/SF167/ProtectedArc.lean#L78)

## lem-guard

**Lemma 21. A common measurement.** [PDF page 54](../paper.pdf#page=54) · [TeX line 4125](../paper.tex#L4125)

For a retained owner whose priority last row occurs as a real label, one set of additional original names and one measurement preserve every designated pair simultaneously. At least one crossing is detected in any pair summing to that last row. Two detections imply designation.

The extremal tests use at most eighteen names per prescribed pair. The original pivots already distinguish the required span. The cographic argument is made after restriction. The resulting masks have rank at most three and are realized by a purchase from the tree.

- [`R67.Era.Season.Scene.guarded`](../formal/RP/SF167/Designated.lean#L92)
- [`R67.Era.Season.Scene.thin_support`](../formal/RP/SF167/RankSupport.lean#L49)
- [`R67.Era.Season.Scene.pool_faithful`](../formal/RP/SF167/RankSupport.lean#L37)
- [`R67.Era.Season.Scene.Upgrade.paired`](../formal/RP/SF167/Designated.lean#L79) · structure field
- [`R67.Era.Season.Scene.Upgrade.rank`](../formal/RP/SF167/Designated.lean#L81) · structure field
- [`R67.Era.Season.Scene.Upgrade.cert`](../formal/RP/SF167/Designated.lean#L77) · structure field
- [`R67.Era.Season.Scene.Roots.special`](../formal/RP/SF167/Designated.lean#L90) · structure field
- [`R67.Era.Season.Scene.pair_test`](../formal/RP/SF167/Designated.lean#L52)
- [`R67.Era.Season.Scene.rebate_or_delete`](../formal/RP/SF167/UpgradedPayment.lean#L64)
- [`R67.Era.Season.small_rank`](../formal/RP/SF167/FourSeats.lean#L98)
- [`R67.Guard.eight_groups`](../formal/RP/SF167/GuardMonotone.lean#L61)
- [`R67.Guard.eighteen`](../formal/RP/SF167/Protect.lean#L45)
- [`R67.Guard.protect`](../formal/RP/SF167/Protect.lean#L62)
- [`R67.Guard.shadow`](../formal/RP/SF167/ShadowSpace.lean#L60)
- [`R67.Guard.side_selection`](../formal/RP/SF167/TwinSelect.lean#L31)
- [`R67.Binary.triple_failure`](../formal/RP/SF167/TwinFree.lean#L25)
- [`R67.Binary.no_dependence`](../formal/RP/SF167/TwinFree.lean#L64)

## lem-joint

**Lemma 22. Joint price bound.** [PDF page 59](../paper.pdf#page=59) · [TeX line 4598](../paper.tex#L4598)

All comparisons use the same tree budget. Restoring gross rewards, grouping known rows, displacing by timely names, the common threshold and the three owner choices are combined with their exact lengths. Receipts spent here are debited in the row calculation.

The mask average and common rank-three test are analytical comparisons. They rely on failure of the public bounded-rank search. They require no hidden identifying information as input.

- [`R67.Era.Season.Scene.Brief.global_cost`](../formal/RP/SF167/JoinedBudget.lean#L70)
- [`R67.Era.Season.Scene.Brief.same_owner`](../formal/RP/SF167/JoinedBudget.lean#L56)
- [`R67.Era.Season.Scene.Brief.upgrade`](../formal/RP/SF167/JoinedBudget.lean#L17)
- [`R67.Era.Season.Scene.Brief.filtered`](../formal/RP/SF167/JoinedBudget.lean#L44)
- [`R67.Era.Season.Scene.Brief.odds`](../formal/RP/SF167/OddRevenue.lean#L72)
- [`R67.Era.Season.Scene.Brief.per_mask`](../formal/RP/SF167/OddRevenue.lean#L29)
- [`R67.Era.Season.Scene.Brief.all_spare`](../formal/RP/SF167/EarlyCapacity.lean#L77)
- [`R67.Era.Season.Scene.Brief.basic_fair`](../formal/RP/SF167/CoinReadout.lean#L24)
- [`R67.Era.Season.Scene.Brief.active_read`](../formal/RP/SF167/CoinReadout.lean#L33)
- [`R67.Era.Season.Scene.Brief.no_duplicate`](../formal/RP/SF167/MaskDrift.lean#L102)
- [`R67.Era.Season.Scene.Brief.idle_bound`](../formal/RP/SF167/IdleRevenue.lean#L108)
- [`R67.Era.Season.Scene.Brief.balance_early`](../formal/RP/SF167/FullMixture.lean#L68)
- [`R67.Era.Season.Scene.Brief.full_cost`](../formal/RP/SF167/FullMixture.lean#L52)
- [`R67.Era.Season.Scene.Brief.partial_market`](../formal/RP/SF167/PeriodBudget.lean#L87)
- [`R67.Era.Season.Scene.Brief.anchor_identity`](../formal/RP/SF167/PeriodBudget.lean#L71)
- [`R67.Era.Season.Scene.Brief.available_funds`](../formal/RP/SF167/FullMixture.lean#L32)
- [`R67.Era.Season.Scene.Brief.full_bound`](../formal/RP/SF167/Surplus.lean#L70)
- [`R67.Era.Season.Scene.Brief.layers`](../formal/RP/SF167/Surplus.lean#L81)
- [`R67.Era.Season.Scene.Brief.displaced_total`](../formal/RP/SF167/Surplus.lean#L44)
- [`R67.Era.Season.Scene.Brief.all_full`](../formal/RP/SF167/ShiftedRow.lean#L73)
- [`R67.Era.Season.Scene.Brief.capital_max`](../formal/RP/SF167/Allowance.lean#L76)
- [`R67.Era.Season.Scene.Brief.clearance`](../formal/RP/SF167/EligibleOffer.lean#L66)
- [`R67.Era.Season.Scene.guarded`](../formal/RP/SF167/Designated.lean#L92)
- [`R67.Era.Season.Scene.rebate_or_delete`](../formal/RP/SF167/UpgradedPayment.lean#L64)
- [`R67.level_majorization`](../formal/RP/SF167/Levels.lean#L61)

## lem-pureincome

**Lemma 23. Pure income.** [PDF page 62](../paper.pdf#page=62) · [TeX line 4804](../paper.tex#L4804)

The charge over pure rows retains the sign of the last-row offset. Disjoint repeated positions receive a reduced payment. Short rows and missing basic rows have separate exposure allowances. The payment bound subtracts the exact integral of the signed adjustment.

The critical pair check uses actual edge labels, notification and a lower bound on a sponsor rate. The statements about mixed rows and group time then close the total revenue bound in the price response proposition.

- [`R67.Era.Season.Scene.Brief.pure_cost`](../formal/RP/SF167/PureLedger.lean#L102)
- [`R67.Era.Season.Scene.Brief.pure_owner`](../formal/RP/SF167/PureLedger.lean#L58)
- [`R67.Era.Season.Scene.Brief.offset_total`](../formal/RP/SF167/PureLedger.lean#L40)
- [`R67.Era.Season.Scene.Brief.credit_time`](../formal/RP/SF167/ClockRate.lean#L61)
- [`R67.Era.Season.Scene.Brief.charged`](../formal/RP/SF167/PriceReserve.lean#L82)
- [`R67.Era.Season.Scene.Brief.last_lower`](../formal/RP/SF167/LastCharge.lean#L68)
- [`R67.Era.Season.Scene.Brief.critical_rate`](../formal/RP/SF167/CriticalIncome.lean#L66)
- [`R67.Era.Season.Scene.Brief.priority_cash`](../formal/RP/SF167/CriticalIncome.lean#L34)
- [`R67.Era.Season.Scene.Brief.early_income`](../formal/RP/SF167/PureInflow.lean#L31)
- [`R67.Era.Season.Scene.Brief.basic_bound`](../formal/RP/SF167/PureInflow.lean#L76)
- [`R67.Era.Season.Scene.Brief.adjustment`](../formal/RP/SF167/ClockRate.lean#L80)
- [`R67.Era.Season.Scene.Brief.small_time`](../formal/RP/SF167/TimingErrors.lean#L17)
- [`R67.Era.Season.Scene.Brief.priority_disjoint`](../formal/RP/SF167/PriorityTime.lean#L44)
- [`R67.Era.Season.Scene.Brief.eligible_pair`](../formal/RP/SF167/NamedTrigger.lean#L81)
- [`R67.Era.Season.Scene.Brief.good_pair_pay`](../formal/RP/SF167/SeatPay.lean#L77)
- [`R67.Era.Season.Scene.Brief.lost_one`](../formal/RP/SF167/PureLedger.lean#L70)
- [`R67.Era.Season.Scene.Brief.gap_paid`](../formal/RP/SF167/PureLedger.lean#L89)
- [`R67.Era.Season.small_rank`](../formal/RP/SF167/FourSeats.lean#L98)
- [`R67.Era.alone_paid`](../formal/RP/SF167/PrivateIncome.lean#L42)
- [`R67.Price.Stats.forecast`](../formal/RP/SF167/Coupled.lean#L11)
