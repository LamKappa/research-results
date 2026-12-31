# Statement map for the deterministic forest algorithm

**AI research candidate · steiner-forests/integer-optimum/v1**

[Article](../paper.pdf) · [Source](../paper.tex) · [Formal target](../formal/Candidate.lean#L15) · [Build](../formal/README.md) · [Audits](../verification.md) · [Machine-readable map](theorems.json)

The [main result](#theorem-a) compares with every feasible edge set. The [implementation statement](#proposition-43) gives both accounts and the five-stack time bound. These statements use the same function. Every other entry identifies a step supporting them. Each declaration link opens its source line.

## How to interpret the links

The labels, lines and pages are for this paper. The [JSON map](theorems.json) includes the statement ranges, hashes of those ranges and the exact declarations. The [source index](claims.json) lists declaration kinds, modules, source spans and reachability from the four entry points taken together. Its 34,093 names include definitions and generated declarations. [Selected signposts](signposts.json) give per-entry membership for 130 of those names.

An intermediate statement may be proved by a group of lemmas, or used only through a consequence in the formal argument. For example, the continuous scan uses a finite mesh in Lean. The physical pricing proof instantiates the charge rule on the specific sets and paths used in the algorithm. The rank proof only needs the lower bound implied by the dimension calculation. The three-vector description is used on actual outside requests. These are proof correspondences. The paper also supplies geometric explanations, intermediate estimates and running-time counts that have no separate verbatim formal claim.

All paths below use the [same formal inputs](inputs.json). The pure and mixed propositions are stated together in Section 20. Their proofs conclude in Sections 23 and 24.

## Theorem A

**Deterministic approximation on original edge indices** · [Page 1](../paper.pdf#page=1) · [TeX lines 141–155](../paper.tex#L141-L155)

One fixed deterministic five-stack program and exponent work on every valid list input. It rejects exactly infeasible instances. Its successful answer is an original-index forest for all demands, costs at most 16563/10000 times each feasible set, and costs zero at zero optimum. The equivalent integer minimum follows by choosing a cheapest set.

[`R65.steiner_forest`](../formal/Candidate.lean#L15) · [`R65.optimum`](../formal/Candidate.lean#L30) · [`R65.complete`](../formal/Candidate.lean#L38) · [`R65.execution`](../formal/RP/SF165/App/Forest.lean#L11)

## Proposition 1

**One decision** · [Page 4](../paper.pdf#page=4) · [TeX lines 315–321](../paper.tex#L315-L321)

For each feasible prefix containing the free edges, combine the stop and all actual residual purchases on the same minimal completion. The drift bound uses coefficient μp and the strict margin ν, including the already served case.

[`R65.App.approved`](../formal/RP/SF165/App/Combine.lean#L39) · [`R65.Offer.combine`](../formal/RP/SF165/Core/Recursion.lean#L79) · [`R65.uniform_drift`](../formal/RP/SF165/Core/Drift.lean#L32) · [`R65.Public.compare_all`](../formal/RP/SF165/Public/Frame.lean#L53) · [`R65.Ledger.pays_all`](../formal/RP/SF165/Ledger/Budgeted.lean#L65)

## Lemma 2

**Replay** · [Page 6](../paper.pdf#page=6) · [TeX lines 472–476](../paper.tex#L472-L476)

Replay a trial in the recorded edge order. Reverse deletion gives a real completion bounded by its real price, link prices and component maxima. The empty trial supplies the ordinary factor-two starting estimate.

[`R67.Net.replay_result`](../formal/RP/SF167/Replay.lean#L82) · [`R67.Net.trial_delivery`](../formal/RP/SF167/TrialReplay.lean#L70) · [`R67.Net.ordinaryUpper`](../formal/RP/SF167/Replay.lean#L104)

## Lemma 3

**Group identity** · [Page 6](../paper.pdf#page=6) · [TeX lines 537–542](../paper.tex#L537-L542)

The historical groups obtained from the comparison links contain all pending owners of a block. Twice their integrated count is the comparison value and is at most the ordinary duration.

[`R67.Net.group_rank`](../formal/RP/SF167/Groups.lean#L59) · [`R67.Net.group_volume`](../formal/RP/SF167/Groups.lean#L50) · [`R65.Public.setup`](../formal/RP/SF165/Public/Scene.lean#L33) · [`R65.Public.compare_all`](../formal/RP/SF165/Public/Frame.lean#L53)

## Lemma 4

**Discounted replay** · [Page 8](../paper.pdf#page=8) · [TeX lines 703–706](../paper.tex#L703-L706)

A rank and path witness for each lowered point permits discounted component maxima in the delivery bound. The real delivery is still tested on every name.

[`R65.Stop.retained`](../formal/RP/SF165/Stop/Replay.lean#L57) · [`R65.Stop.deliver`](../formal/RP/SF165/Stop/Replay.lean#L117) · [`R65.Stop.rests`](../formal/RP/SF165/Stop/Program.lean#L73)

## Lemma 5

**Two prescribed vertices** · [Page 10](../paper.pdf#page=10) · [TeX lines 807–819](../paper.tex#L807-L819)

For the stated finite rooted search, unrooted or rooted improvement is allowed. Otherwise all trees through the pin satisfy the loss bound. The formal calculation uses the two-terminal tables and the leaf reduction.

[`R65.Stop.Leaf.test_bound`](../formal/RP/SF165/Stop/NoHit.lean#L17) · [`R67.Net.Band.two_ports`](../formal/RP/SF167/BandChain.lean#L15) · [`R67.Net.Band.final_chain`](../formal/RP/SF167/BandChain.lean#L49) · [`R67.Net.Band.Desk.print_spec`](../formal/RP/SF167/DeskPush.lean#L74) · [`R65.Stop.Leaf.failed_at`](../formal/RP/SF165/Stop/Probe.lean#L79) · [`R65.Stop.Fast.Market.select`](../formal/RP/SF165/Stop/FastShop.lean#L79)

## Lemma 6

**Discrete arrivals** · [Page 12](../paper.pdf#page=12) · [TeX lines 1001–1009](../paper.tex#L1001-L1009)

At every true state the finite law has the specified one-key hit and two-key miss bounds. Signed comparison prices imply the batch-cost inequality. Probabilities are used in the proof of a deterministic enumeration.

[`R65.Stop.Units.Auction.Record.finish`](../formal/RP/SF165/Stop/Register.lean#L136) · [`R65.Stop.Units.Auction.Rules.marginal`](../formal/RP/SF165/Stop/Batch.lean#L90) · [`R65.Stop.Units.Auction.Rules.joint`](../formal/RP/SF165/Stop/Batch.lean#L97) · [`R65.Stop.Units.Auction.Rules.batch_bill`](../formal/RP/SF165/Stop/BatchBound.lean#L54) · [`R65.Stop.Domain.joint`](../formal/RP/SF165/Stop/Family.lean#L63) · [`R65.Stop.Fast.Market.batch`](../formal/RP/SF165/Stop/FastBatch.lean#L62)

## Lemma 7

**Degree budget** · [Page 15](../paper.pdf#page=15) · [TeX lines 1188–1193](../paper.tex#L1188-L1193)

The channel and winner counts give a nonnegative degree surplus and a lower bound on total last-leaf credit. The formal scan uses a common rational mesh.

[`R65.Stop.Cut.Scan.total`](../formal/RP/SF165/Stop/Survival.lean#L98) · [`R65.Stop.Cut.Scan.census`](../formal/RP/SF165/Stop/Degrees.lean#L76) · [`R65.Stop.Cut.Scan.leaf_tail`](../formal/RP/SF165/Stop/Degrees.lean#L88)

## Lemma 8

**A suffix of a scan** · [Page 16](../paper.pdf#page=16) · [TeX lines 1280–1284](../paper.tex#L1280-L1284)

For a qualifying vertex the integrated vacancy on a suffix up to the original second prize is at most half of the suffix length. Empty suffixes give zero.

[`R65.Stop.Cut.Scan.double_cut`](../formal/RP/SF165/Stop/Double.lean#L62) · [`R65.Stop.Cut.Scan.suffix`](../formal/RP/SF165/Stop/Suffix.lean#L65)

## Lemma 9

**Sharing the cost of the links** · [Page 16](../paper.pdf#page=16) · [TeX lines 1316–1322](../paper.tex#L1316-L1322)

The simultaneous comparison and the protected interval partition give the displayed bound on the first deficit. The formal proof combines pointwise and suffix estimates, including ties.

[`R65.Stop.Layer.uncapped`](../formal/RP/SF165/Stop/Qualify.lean#L106) · [`R65.Stop.Layer.persists`](../formal/RP/SF165/Stop/Qualify.lean#L133) · [`R65.Stop.Layer.combined`](../formal/RP/SF165/Stop/Global.lean#L23) · [`R65.Stop.Field.same_charge`](../formal/RP/SF165/Stop/Account.lean#L55) · [`R65.Stop.Layer.total_vacancy`](../formal/RP/SF165/Stop/VacancyBill.lean#L76)

## Lemma 10

**Second point** · [Page 19](../paper.pdf#page=19) · [TeX lines 1484–1487](../paper.tex#L1484-L1487)

For a stable tree with a possibly paid maximum, the remaining steps admit the stated expected increment. Equivalently the suffix gain is bounded from below relative to the singleton budget. A deterministic choice of surviving tails suffices.

[`R65.Stop.Body.universal`](../formal/RP/SF165/Stop/GateProof.lean#L68) · [`R65.Stop.Offer.Splice.step`](../formal/RP/SF165/Stop/CutMenu.lean#L63) · [`R65.Stop.Offer.Splice.bound`](../formal/RP/SF165/Stop/Splice.lean#L43) · [`R65.Stop.Offer.Stable.bound`](../formal/RP/SF165/Stop/Splice.lean#L68) · [`R65.Stop.blend`](../formal/RP/SF165/Stop/GateAlgebra.lean#L54)

## Proposition 11

**Stopping** · [Page 20](../paper.pdf#page=20) · [TeX lines 1631–1634](../paper.tex#L1631-L1634)

The stopping rule satisfies the first node estimate and the scalar combination. The formal proof sums the three time ranges and uses outward rational bounds for the powers. Its coefficient is a component of the full induction.

[`R65.Stop.complete`](../formal/RP/SF165/Stop/Complete.lean#L19) · [`R65.Clock.stopping`](../formal/RP/SF165/Core/Telescope.lean#L92) · [`R65.Clock.check`](../formal/RP/SF165/Core/Numeric.lean#L11) · [`R65.finishClock`](../formal/RP/SF165/Core/Drift.lean#L12) · [`R65.App.stopped`](../formal/RP/SF165/App/SettledStop.lean#L15)

## Lemma 12

**Deletion test** · [Page 22](../paper.pdf#page=22) · [TeX lines 1765–1771](../paper.tex#L1765-L1771)

For a real purchase, injectivity of the realized masks on a space containing all deleted labels suffices for completion. Collision filtering gives the required joint measurement on surviving claims.

[`R67.Net.retire`](../formal/RP/SF167/Parity.lean#L122) · [`R67.Net.can_redeem`](../formal/RP/SF167/PhysicalPrice.lean#L120) · [`R67.Bid.joint`](../formal/RP/SF167/Bids.lean#L73) · [`R67.Bid.secured`](../formal/RP/SF167/Pooling.lean#L58)

## Lemma 13

**Pricing a binary space** · [Page 23](../paper.pdf#page=23) · [TeX lines 1835–1842](../paper.tex#L1835-L1842)

For each space generated by at most the fixed rank limit of public rows, the lifted search is sound and includes a least-price detecting set. Failure bounds every eligible order. The tests preserve original edge identity.

[`R67.Lift.sound`](../formal/RP/SF167/RankMenu.lean#L41) · [`R67.Lift.complete`](../formal/RP/SF167/RankMenu.lean#L47) · [`R67.Lift.offers_exact`](../formal/RP/SF167/RankMenu.lean#L65) · [`R65.Supply.rank_miss`](../formal/RP/SF165/Supply/Rank.lean#L84) · [`R65.Supply.Cost.liftMenu`](../formal/RP/SF165/Supply/RankTime.lean#L104) · [`R65.Supply.Cost.rankSale`](../formal/RP/SF165/Supply/RankTime.lean#L146)

## Lemma 14

**Simultaneous lists** · [Page 25](../paper.pdf#page=25) · [TeX lines 1966–1977](../paper.tex#L1966-L1977)

A binary matrix of fixed column incidence bound has a deterministic family of short lists with the stated omission bound and simultaneous faithfulness for every retained subset. The cost is polynomial for fixed list parameters.

[`Tickets.weighted_correct`](../formal/RP/Ticket/Weighted.lean#L22) · [`Tickets.schedule_length`](../formal/RP/Ticket/Schedule.lean#L55) · [`Tickets.schedule_rate`](../formal/RP/Ticket/Schedule.lean#L61) · [`Tickets.faithful_set`](../formal/RP/Ticket/Matrix.lean#L44) · [`Tickets.all_subsets`](../formal/RP/Ticket/Matrix.lean#L72) · [`Tempo.Joint.Ready.namedPages`](../formal/RP/SF167/SyncCall.lean#L252)

## Proposition 15

**A common refund** · [Page 27](../paper.pdf#page=27) · [TeX lines 2163–2178](../paper.tex#L2163-L2178)

One bounded refund vector for a fixed minimal optimum precedes every price and batch. It covers all surviving claims by deletion and gives the residual inequality after public failure. The second assertion uses the ledger, closure response and level averages together.

[`R65.Rebate.usable`](../formal/RP/SF165/Ledger/Coupon.lean#L89) · [`R65.Ledger.Fixed.all`](../formal/RP/SF165/Ledger/FixedPay.lean#L20) · [`R65.Ledger.Receipt.valid`](../formal/RP/SF165/Ledger/Receipt.lean#L33) · [`R65.Ledger.pays_all`](../formal/RP/SF165/Ledger/Budgeted.lean#L65) · [`R65.Smooth.Market.shifted`](../formal/RP/SF165/Joint/Transfer.lean#L56) · [`R65.income_ledger`](../formal/RP/SF165/App/Theorem.lean#L10)

## Lemma 16

**Simultaneous rounding** · [Page 29](../paper.pdf#page=29) · [TeX lines 2287–2299](../paper.tex#L2287-L2299)

For any admissible refund vector and completion costs, the public coordinate rounding satisfies the slot inequality. Repeated orders retain separate identities. The collision and quadratic estimates apply before union by real edge ID.

[`R65.Sale.Pack.start_bound`](../formal/RP/SF165/Sale/Compression.lean#L155) · [`R65.Sale.Pack.universal`](../formal/RP/SF165/Sale/UniformBound.lean#L44) · [`R65.Sale.point`](../formal/RP/SF165/Sale/Pool.lean#L60) · [`R65.Sale.pooled`](../formal/RP/SF165/Sale/Fund.lean#L34) · [`Tempo.Joint.Public.purchase65`](../formal/RP/SF165/Sale/Dispatch.lean#L79)

## Lemma 17

**Compatibility** · [Page 31](../paper.pdf#page=31) · [TeX lines 2426–2429](../paper.tex#L2426-L2429)

A recipient intersecting a priority signature with a separate two-crossing record is one of its two actual side labels. Both the priority and the private interval conditions are used.

[`R67.Era.same_last`](../formal/RP/SF167/ClosingSide.lean#L55) · [`R65.Rebate.consistent`](../formal/RP/SF165/Ledger/Payees.lean#L81) · [`R65.Ledger.Fixed.label_choice`](../formal/RP/SF165/Ledger/Fixed.lean#L43)

## Lemma 18

**Sparsity** · [Page 31](../paper.pdf#page=31) · [TeX lines 2466–2478](../paper.tex#L2466-L2478)

For either tree-path system under the specified quotients and restrictions, the number of distinct nonzero rows is bounded by the stated multiples of rank. The formal proof uses a graph representation of dependencies.

[`R67.Net.user_code`](../formal/RP/SF167/Cographic.lean#L145) · [`R67.Hierarchy.code`](../formal/RP/SF167/PublicRank.lean#L15) · [`R67.PotentialCode.kernel_count`](../formal/RP/SF167/SparseCode.lean#L99) · [`R67.PotentialCode.sparse`](../formal/RP/SF167/SparseCode.lean#L156) · [`R67.Hierarchy.sparse`](../formal/RP/SF167/PublicRank.lean#L25)

## Lemma 19

**Simultaneous deletion** · [Page 32](../paper.pdf#page=32) · [TeX lines 2499–2507](../paper.tex#L2499-L2507)

A measurement faithful on the surviving span suffices to release the fixed amounts simultaneously. The proof uses reservation, greedy selection in a quotient and replacement of each reserved sum by one side before restoring the demands.

[`R67.Net.Receipts.select`](../formal/RP/SF167/VoucherInvoice.lean#L55) · [`R67.escrow_faithful`](../formal/RP/SF167/Reserve.lean#L42) · [`R67.Wide.third_combine`](../formal/RP/SF167/ThirdSelect.lean#L15) · [`R67.Net.redeem`](../formal/RP/SF167/PhysicalPrice.lean#L46) · [`R65.Ledger.Fixed.terms`](../formal/RP/SF165/Ledger/Fixed.lean#L55) · [`R65.Ledger.Fixed.all`](../formal/RP/SF165/Ledger/FixedPay.lean#L20)

## Lemma 20

**Removing auxiliary edges** · [Page 34](../paper.pdf#page=34) · [TeX lines 2696–2699](../paper.tex#L2696-L2699)

A strict gain in the working graph becomes a certified order on real IDs. Cancel competing claims, compensate a positive substitute and recompute all measurements after auxiliary edges have been removed.

[`R65.Supply.Provisional.compensate`](../formal/RP/SF165/Supply/Collision.lean#L103) · [`R65.Supply.Pins.recovered`](../formal/RP/SF165/Supply/Graph.lean#L83) · [`R65.Supply.Pins.verified`](../formal/RP/SF165/Supply/Delivery.lean#L46) · [`R65.Supply.Pins.success`](../formal/RP/SF165/Supply/Delivery.lean#L122)

## Proposition 21

**Physical comparison** · [Page 36](../paper.pdf#page=36) · [TeX lines 2811–2821](../paper.tex#L2811-L2821)

For the registered comparison with fixed paths, allowed replacement names and residual charges, rejection implies one consistent choice of selected rows and joint charge bound. The formal proof uses the concrete comparison records and the same upper allowance per owner.

[`R65.Supply.Pins.Denied.joint`](../formal/RP/SF165/Supply/Physical.lean#L116) · [`R65.Supply.Pins.Denied.original`](../formal/RP/SF165/Supply/Physical.lean#L138) · [`R65.Supply.Transport.Frame.earns`](../formal/RP/SF165/Supply/Settlement.lean#L221) · [`R65.Supply.Sale.Certified.combine`](../formal/RP/SF165/Supply/JointOffers.lean#L106) · [`R65.Supply.Sale.Certified.family`](../formal/RP/SF165/Supply/JointOffers.lean#L145)

## Lemma 22

**Common edge capacities** · [Page 36](../paper.pdf#page=36) · [TeX lines 2885–2899](../paper.tex#L2885-L2899)

With the specified current lists, permitted charges can be reassigned simultaneously under common capacities and small-scale bounds. Each charged row also has actual return paths. Capacity transfers are proof witnesses.

[`R65.Supply.Transport.Frame.weighted_cuts`](../formal/RP/SF165/Supply/Flow.lean#L114) · [`R65.Supply.Transport.Frame.possible`](../formal/RP/SF165/Supply/Flow.lean#L135) · [`R65.Supply.Transport.Frame.cash_full`](../formal/RP/SF165/Supply/Settlement.lean#L45) · [`R65.Supply.Transport.Frame.cash_limit`](../formal/RP/SF165/Supply/Settlement.lean#L50) · [`R65.Supply.Transport.Frame.endpoint`](../formal/RP/SF165/Supply/Settlement.lean#L84) · [`R65.Supply.Transport.Frame.returns`](../formal/RP/SF165/Supply/Settlement.lean#L98) · [`R65.Supply.Transport.Frame.local_cash`](../formal/RP/SF165/Supply/Settlement.lean#L179)

## Lemma 23

**Realization** · [Page 40](../paper.pdf#page=40) · [TeX lines 3181–3192](../paper.tex#L3181-L3192)

A valid working prefix supports the next table call with the stated debit and merger allowance. Negative pieces and posted task lists have realizations. The formal evaluator also bounds descent and re-entry.

[`R65.Supply.Sale.Dispatch.route_run`](../formal/RP/SF165/Supply/Routes.lean#L352) · [`R65.Supply.Sale.Dispatch.routeBy_ok`](../formal/RP/SF165/Supply/Routes.lean#L433) · [`R65.Supply.Sale.Dispatch.up_ok`](../formal/RP/SF165/Supply/Ship.lean#L77) · [`R65.Supply.Sale.Dispatch.alert_ok`](../formal/RP/SF165/Supply/Ship.lean#L154) · [`R65.Supply.Sale.Dispatch.deal`](../formal/RP/SF165/Supply/Dispatch.lean#L396) · [`R65.Supply.Sale.Dispatch.dispatch_ok`](../formal/RP/SF165/Supply/Dispatch.lean#L312)

## Lemma 24

**Local concentration** · [Page 47](../paper.pdf#page=47) · [TeX lines 3704–3711](../paper.tex#L3704-L3711)

For activated rows at or below the chosen scale, the local total duration is controlled by capped edge mass near the set of sites. The proof iterates this estimate over the finite attachment rounds.

[`R65.Supply.Net.Source.priced`](../formal/RP/SF165/Supply/Carrier.lean#L410) · [`R65.Supply.Net.Source.new_density`](../formal/RP/SF165/Supply/Carrier.lean#L514) · [`R65.Supply.Net.Tower.screen`](../formal/RP/SF165/Supply/Movement.lean#L452)

## Lemma 25

**Simultaneous response** · [Page 52](../paper.pdf#page=52) · [TeX lines 4073–4087](../paper.tex#L4073-L4087)

The publicly computed mixture transfers every compatible row inequality to the same response for any closed set. The signed cost is bounded by one certificate tolerance plus the two-coordinate scan loss.

[`R65.Smooth.Market.shifted`](../formal/RP/SF165/Joint/Transfer.lean#L56) · [`R65.Smooth.Market.paid`](../formal/RP/SF165/Joint/Budget.lean#L67) · [`R65.Smooth.regret`](../formal/RP/SF165/Joint/Regret.lean#L64) · [`R65.Smooth.Market.common`](../formal/RP/SF165/Joint/Common.lean#L51) · [`Tempo.Joint.FastMarket.reply`](../formal/RP/SF165/Joint/TimeResponse.lean#L46)

## Lemma 26

**Price certificate** · [Page 57](../paper.pdf#page=57) · [TeX lines 4491–4497](../paper.tex#L4491-L4497)

The fixed finite certificate gives the payment, eligibility and posterior tests on every stated price region. Lean uses exact plan means and checked upper bounds on competing charges. The independent rational replay also checks the unpadded data.

[`R65.Rate.Atlas.action_paid`](../formal/RP/SF165/Rate/Payment.lean#L74) · [`R65.Rate.Atlas.action_posterior`](../formal/RP/SF165/Rate/Strategy.lean#L38) · [`R65.Rate.Cell.paid`](../formal/RP/SF165/Rate/Payment.lean#L55) · [`R65.Rate.margin_polar`](../formal/RP/SF165/Rate/Affine.lean#L57) · [`R65.Rate.Fast.local_sound`](../formal/RP/SF165/Rate/Limits.lean#L111) · [`R65.Rate.Fast.Evidence.sound`](../formal/RP/SF165/Rate/Local.lean#L16)

## Lemma 27

**Loss in separating meetings** · [Page 61](../paper.pdf#page=61) · [TeX lines 4798–4805](../paper.tex#L4798-L4805)

The width-three meeting relation permits bounded parts with at most six ε times the comparison cost in lost duration. The formal separating set may include additional rows and still satisfies the same cap.

[`R67.Era.Season.global_debit`](../formal/RP/SF167/ChargeBranches.lean#L43) · [`R65.Ledger.variable_groups`](../formal/RP/SF165/Ledger/Rescale.lean#L24) · [`R65.Ledger.Rails.budget`](../formal/RP/SF165/Ledger/Schedulers.lean#L47) · [`R65.Ledger.Rails.build`](../formal/RP/SF165/Ledger/Schedulers.lean#L58) · [`R65.Ledger.Rails.thin`](../formal/RP/SF165/Ledger/Orders.lean#L21)

## Proposition 28

**Shared cost** · [Page 64](../paper.pdf#page=64) · [TeX lines 5043–5055](../paper.tex#L5043-L5055)

For each compatible profile and the same enlarged registers, the combined budget and every faithful measurement with allowed unused crossings obey the two stated bounds. The measurements are for the proof only.

[`R65.Supply.Period.combined`](../formal/RP/SF165/Supply/Integrated.lean#L61) · [`R65.Supply.Period.limit_eq`](../formal/RP/SF165/Supply/Idle.lean#L116) · [`R65.Supply.Period.measured`](../formal/RP/SF165/Supply/Idle.lean#L123) · [`R65.Supply.Period.idle`](../formal/RP/SF165/Supply/Idle.lean#L130) · [`R65.Supply.Pins.Ordinary.timed`](../formal/RP/SF165/Supply/Timed.lean#L63)

## Lemma 29

**Two uses of the same support** · [Page 67](../paper.pdf#page=67) · [TeX lines 5267–5275](../paper.tex#L5267-L5275)

At a fixed owner and support the two relay comparisons bound the base, protected crossings and waiting payments plus the maximum of the two aggregate supplements. Discarding an additional nonnegative term gives the printed inequality.

[`R65.Supply.Pins.Relay.joint`](../formal/RP/SF165/Supply/RelayFunds.lean#L134) · [`R65.Supply.Pins.seeds`](../formal/RP/SF165/Supply/Seeds.lean#L78) · [`R65.Supply.Pins.Relay.transact`](../formal/RP/SF165/Supply/RelayOrder.lean#L122) · [`R65.Supply.Pins.Relay.revenue`](../formal/RP/SF165/Supply/RelayFunds.lean#L107) · [`R65.Supply.Pins.Confined.extra_via`](../formal/RP/SF165/Supply/Inactive.lean#L96)

## Lemma 30

**Activating names** · [Page 68](../paper.pdf#page=68) · [TeX lines 5348–5350](../paper.tex#L5348-L5350)

At the same support the failed rank search pays the other aggregate supplement. The comparison can introduce many temporary names only in the proof, through the reduced linear system.

[`R65.Supply.Pins.Relay.activate`](../formal/RP/SF165/Supply/Sparse.lean#L40) · [`R65.Supply.Activation.obtain_run`](../formal/RP/SF165/Supply/Run.lean#L60) · [`R65.Supply.Activation.Skeleton.together`](../formal/RP/SF165/Supply/Folds.lean#L107) · [`R65.Supply.Activation.Run.single_loss`](../formal/RP/SF165/Supply/Gain.lean#L37) · [`R65.Supply.Rejects.cut`](../formal/RP/SF165/Supply/Rank.lean#L114)

## Proposition 31

**Pure positions** · [Page 71](../paper.pdf#page=71) · [TeX lines 5605–5624](../paper.tex#L5605-L5624)

For every owner the pure payments give the stated local lower bounds and the integrated inequality with the same advances to mixed records. The formal proof also applies the absent-row adjustment when combining the accounts.

[`R65.Ledger.Round.sole`](../formal/RP/SF165/Ledger/BasicDays.lean#L64) · [`R65.Ledger.settle_day`](../formal/RP/SF165/Ledger/Warrant.lean#L42) · [`R65.Ledger.full_book`](../formal/RP/SF165/Ledger/FullBook.lean#L66) · [`R65.Rate.LocalCharge.instant`](../formal/RP/SF165/Rate/LocalCharge/Final.lean#L65) · [`R65.Ledger.daily_net`](../formal/RP/SF165/Ledger/Gather.lean#L76) · [`R65.Ledger.Round.main_entry`](../formal/RP/SF165/Ledger/Origin.lean#L78)

## Proposition 32

**Mixed positions** · [Page 72](../paper.pdf#page=72) · [TeX lines 5637–5656](../paper.tex#L5637-L5656)

The mixed payments cover the regular, senior and irregular net requirements, using the common cutoff and the same table. Their cost includes the shared error allowance and the same receipt shares as the deletion proof.

[`R65.Stop.Mixed.complete`](../formal/RP/SF165/Stop/Mixed/Complete.lean#L75) · [`R65.Stop.Mixed.provide`](../formal/RP/SF165/Stop/Mixed/Complete.lean#L45) · [`R65.Stop.Mixed.per_occurrence`](../formal/RP/SF165/Stop/Mixed/Complete.lean#L33) · [`R65.Stop.Mixed.total_budget`](../formal/RP/SF165/Stop/Mixed/Billing.lean#L93)

## Lemma 33

**Additional coordinates** · [Page 73](../paper.pdf#page=73) · [TeX lines 5769–5780](../paper.tex#L5769-L5780)

A simultaneous enlargement by at most twelve coordinates for each other basic row distinguishes the two prescribed pairs under full-vector sum equality. In total at most 25 times the common cutoff names are used.

[`R65.Test.joint`](../formal/RP/SF165/Ledger/Triple.lean#L64) · [`R65.Ledger.all_tests`](../formal/RP/SF165/Ledger/Extend.lean#L38) · [`R65.Ledger.registers`](../formal/RP/SF165/Ledger/Extend.lean#L68)

## Lemma 34

**Parity test** · [Page 74](../paper.pdf#page=74) · [TeX lines 5843–5850](../paper.tex#L5843-L5850)

For finite undirected graphs the stated rational odd-subset cut tests give an even-subgraph law. The formal proof derives odd-cut domination internally. The manuscript uses its equivalent signed-cost consequence.

[`R65.Rate.Graph.even_law`](../formal/RP/SF165/Rate/Graph/EvenHull.lean#L17) · [`R65.Rate.Graph.hull_of`](../formal/RP/SF165/Rate/Graph/EvenHull.lean#L62) · [`R65.Rate.Graph.Ends.joins`](../formal/RP/SF165/Rate/Graph/Join.lean#L13)

## Lemma 35

**Public bit** · [Page 75](../paper.pdf#page=75) · [TeX lines 5950–5957](../paper.tex#L5950-L5957)

For a favored owner the public-row distribution and actual corrected bit yield the first-bit charge, including one signed-pair term per unordered pair. The formal sum over ordered partners carries a factor of one half.

[`R65.Supply.Bias.collect`](../formal/RP/SF165/Supply/Bias/Final.lean#L32) · [`R65.Supply.Bias.earned_all`](../formal/RP/SF165/Supply/Bias/Expectation.lean#L104) · [`R65.Supply.Bias.public_code`](../formal/RP/SF165/Supply/Bias/Public.lean#L57) · [`R65.Supply.Bias.faithful_basic`](../formal/RP/SF165/Supply/Bias/Witness.lean#L32)

## Lemma 36

**Internal bridges** · [Page 77](../paper.pdf#page=77) · [TeX lines 6072–6082](../paper.tex#L6072-L6082)

In the graph of the restricted edge labels there is a bit reading one on the last label with the stated probabilities on boundaries, bridges, strong and remaining internal edges. The measured weights are on the actual original edges.

[`R65.Rate.Graph.Code.open_bridge`](../formal/RP/SF165/Rate/Graph/Prices.lean#L127) · [`R65.Rate.Graph.View.open_bridge`](../formal/RP/SF165/Rate/Graph/Single.lean#L16) · [`R65.Rate.Graph.physical_code`](../formal/RP/SF165/Rate/Graph/Source.lean#L55)

## Lemma 37

**Port ranks** · [Page 78](../paper.pdf#page=78) · [TeX lines 6133–6144](../paper.tex#L6133-L6144)

The ordinary and port-restricted rank inequalities hold for the stated sets after quotienting by all boundaries. The joint estimate requires the one-port choice and distinct classes modulo the designated subspace. The formal rank bound needs only the inequality direction of the intermediate dimension calculation.

[`R65.Rate.Graph.four_ports`](../formal/RP/SF165/Rate/Graph/Quarter.lean#L65) · [`R65.Rate.Graph.joint_rank`](../formal/RP/SF165/Rate/Graph/JointRank.lean#L52)

## Lemma 38

**Joint income** · [Page 79](../paper.pdf#page=79) · [TeX lines 6275–6283](../paper.tex#L6275-L6283)

Under the stated protected-space hypothesis the single-bit and multibit income estimates hold for the same edge weights. The extension uses a weighted choice of independent classes and preserves the assigned boundary constraints.

[`R65.Rate.Graph.View.trading`](../formal/RP/SF165/Rate/Graph/Trading.lean#L48) · [`R65.Rate.Graph.View.single_income`](../formal/RP/SF165/Rate/Graph/Ceiling.lean#L62) · [`R65.Rate.Graph.View.ordinary_income`](../formal/RP/SF165/Rate/Graph/Income.lean#L53) · [`R65.Rate.Graph.View.joint_income`](../formal/RP/SF165/Rate/Graph/Income.lean#L63) · [`R65.Ledger.ceiling`](../formal/RP/SF165/Ledger/Fair.lean#L112)

## Lemma 39

**Three vectors** · [Page 80](../paper.pdf#page=80) · [TeX lines 6350–6358](../paper.tex#L6350-L6358)

For a triple of actual nonroot directions summing to the root, the block and boundary classification yields the stated price-relevant alternatives. The geometric cases are separate declarations. The combined application uses outside requests with fixed opposite ports.

[`R65.Rate.Graph.Code.bare_triple`](../formal/RP/SF165/Rate/Graph/BareTriple.lean#L44) · [`R65.Rate.Graph.Code.wall_pair`](../formal/RP/SF165/Rate/Graph/WallTriple.lean#L18) · [`R65.Rate.Graph.Code.single_wall`](../formal/RP/SF165/Rate/Graph/WallTriple.lean#L55) · [`R65.Rate.Graph.Code.bridge_walls`](../formal/RP/SF165/Rate/Graph/Twin.lean#L62) · [`R65.Rate.Graph.Code.triple`](../formal/RP/SF165/Rate/Graph/Triple.lean#L49)

## Lemma 40

**Two actual crossings** · [Page 81](../paper.pdf#page=81) · [TeX lines 6394–6403](../paper.tex#L6394-L6403)

An outside real direction and two actual projections with the prescribed sum give a free boundary, an admissible port quotation, or the two unused-mass lower bounds of the third alternative. The application needs only the resulting price inequalities.

[`R65.Rate.Graph.View.quote_double`](../formal/RP/SF165/Rate/Graph/DoubleQuote.lean#L16) · [`R65.Rate.Graph.Code.double_class`](../formal/RP/SF165/Rate/Graph/Twin.lean#L36) · [`R65.Rate.Graph.Code.bridge_class`](../formal/RP/SF165/Rate/Graph/Twin.lean#L78)

## Lemma 41

**Crossing payments** · [Page 82](../paper.pdf#page=82) · [TeX lines 6468–6479](../paper.tex#L6468-L6479)

The same allocation covers the head, gives nonnegative amounts on other rows, gives the stronger outside and nonsingle rates, and covers the complementary two-occurrence test. This uses the actual crossing-label checks.

[`R65.Supply.Fuel.firing`](../formal/RP/SF165/Supply/Fuel/Final.lean#L42) · [`R65.Supply.Fuel.head`](../formal/RP/SF165/Supply/Fuel/Head.lean#L97) · [`R65.Supply.Fuel.positive`](../formal/RP/SF165/Supply/Fuel/Private.lean#L48) · [`R65.Supply.Fuel.outer`](../formal/RP/SF165/Supply/Fuel/Private.lean#L83) · [`R65.Supply.Fuel.across`](../formal/RP/SF165/Supply/Fuel/Private.lean#L93)

## Lemma 42

**Group payment** · [Page 88](../paper.pdf#page=88) · [TeX lines 6977–6983](../paper.tex#L6977-L6983)

The position payments cover the joint award and the signed lifetime adjustments up to the short private intervals and the group errors. Accounting by group uses the same two endpoints throughout each owner's lifetime.

[`R65.Ledger.Round.all_charges`](../formal/RP/SF165/Ledger/Seating.lean#L91) · [`R65.Ledger.cell_pay`](../formal/RP/SF165/Ledger/TwoPorts.lean#L107) · [`R65.Ledger.integrated`](../formal/RP/SF165/Ledger/Charges.lean#L55) · [`R65.Ledger.senior_room`](../formal/RP/SF165/Ledger/TwoPorts.lean#L78) · [`R65.Ledger.irregular`](../formal/RP/SF165/Ledger/Irregular.lean#L88)

## Proposition 43

**Uniform implementation** · [Page 91](../paper.pdf#page=91) · [TeX lines 7224–7232](../paper.tex#L7224-L7232)

One rational control trace has the two polynomial charges in Section 26. The bit computation for the same function starts and ends with empty auxiliary stacks and charges control, input and output. The exponent is fixed before the input. The claim is existence, with no extraction or practical exponent asserted.

[`R65.execution`](../formal/RP/SF165/App/Forest.lean#L11) · [`Tempo.Joint.same_program`](../formal/RP/SF167/SyncBoth.lean#L41) · [`Tempo.Joint.Strong.lowered`](../formal/RP/SF167/SyncFinal.lean#L20) · [`Tempo.Stack.implements`](../formal/RP/Tempo/Lower.lean#L59) · [`Tempo.Stack.stack_transfer`](../formal/RP/Tempo/Five.lean#L15)

## Separate checks

These supplementary checks are run outside the imported solver. Their files are included in the [complete source list](inputs.json).

* [Types over the original input lists](../formal/Audit/C21Contract.lean#L51) cover the physical definitions, comparisons and program relation.
* [Existence, output uniqueness and cost of every run](../formal/Audit/Traces.lean#L55) follow from the constructed solver, the operational bound and uniqueness of the machine semantics.
* [Printed clock coefficient](../formal/Audit/Decimal.lean#L69), [ledger allowance](../formal/Audit/Decimal.lean#L84) and [response error](../formal/Audit/Decimal.lean#L90) are checked with rational inequalities.
