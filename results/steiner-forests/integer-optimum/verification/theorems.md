# Statements and proof locations

[Article](../paper.pdf) · [Source](../paper.tex) · [All locations and hashes](theorems.json) · [Independent specification checks](contracts.md) · [Replay scope](../verification.md) · [Proof guide and auxiliary scope](../proof.md) · [Build](../formal/README.md)

The third column refers to the [integer version at its release commit](https://github.com/LamKappa/research-results/tree/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum). Its numbering is independent of the present one. The earlier Theorem A implies no claim about the LP in this edition. Section 3 applies a stronger intermediate comparison to this new relaxation.

The table provides one starting point for each statement. Below it each entry gives the scope, other supporting declarations, and a resource qualification. The full JSON map keeps every location, including definitions, implementation bounds and results retained for comparison with version 1. The links identify proof steps that can supply a statement jointly. No claim of a line-by-line translation is intended.

|This edition|Subject and source|Version 1|One formal step|
|---|---|---|---|
|[Theorem 1.1](../paper.pdf#page=4)|[Deterministic forest and cost-dependent relaxation](../paper.tex#L174-L197)|[A · p. 1](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L141-L155)|[`R65.Journal.steiner_forest`](../formal/RP/SF165LP/Result.lean#L44-L57)|
|[Lemma 2.1](../paper.pdf#page=10)|[Deletion test](../paper.tex#L715-L722)|[12 · p. 22](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L1765-L1771)|[`R67.Net.retire`](../formal/RP/SF167/Parity.lean#L122-L142)|
|[Proposition 3.1](../paper.pdf#page=12)|[Common comparison](../paper.tex#L815-L828)|New|[`R65.Journal.joint_terms`](../formal/RP/SF165LP/Certified.lean#L22-L50)|
|[Proposition 3.2](../paper.pdf#page=13)|[One decision](../paper.tex#L922-L935)|[1 · p. 4](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L315-L321)|[`R65.Journal.Comparison.decision`](../formal/RP/SF165LP/Terms.lean#L78-L93)|
|[Lemma 4.1](../paper.pdf#page=15)|[Replay](../paper.tex#L1127-L1131)|[2 · p. 6](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L472-L476)|[`R67.Net.replay_result`](../formal/RP/SF167/Replay.lean#L82-L98)|
|[Lemma 4.2](../paper.pdf#page=16)|[Group identity](../paper.tex#L1200-L1205)|[3 · p. 6](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L537-L542)|[`R67.Net.group_rank`](../formal/RP/SF167/Groups.lean#L59-L71)|
|[Lemma 5.1](../paper.pdf#page=19)|[Discounted replay](../paper.tex#L1422-L1425)|[4 · p. 8](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L703-L706)|[`R65.Stop.retained`](../formal/RP/SF165/Stop/Replay.lean#L57-L82)|
|[Lemma 5.2](../paper.pdf#page=20)|[Two prescribed vertices](../paper.tex#L1514-L1526)|[5 · p. 10](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L807-L819)|[`R65.Stop.Leaf.test_bound`](../formal/RP/SF165/Stop/NoHit.lean#L17-L49)|
|[Lemma 5.3](../paper.pdf#page=21)|[Discrete arrivals](../paper.tex#L1574-L1582)|[6 · p. 12](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L1001-L1009)|[`R65.Stop.Units.Auction.Record.finish`](../formal/RP/SF165/Stop/Register.lean#L136-L144)|
|[Lemma 5.4](../paper.pdf#page=23)|[Degree budget](../paper.tex#L1799-L1804)|[7 · p. 15](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L1188-L1193)|[`R65.Stop.Cut.Scan.total`](../formal/RP/SF165/Stop/Survival.lean#L98-L108)|
|[Lemma 5.5](../paper.pdf#page=25)|[A suffix of a scan](../paper.tex#L1888-L1892)|[8 · p. 16](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L1280-L1284)|[`R65.Stop.Cut.Scan.double_cut`](../formal/RP/SF165/Stop/Double.lean#L62-L78)|
|[Lemma 5.6](../paper.pdf#page=25)|[Sharing the cost of the links](../paper.tex#L1920-L1926)|[9 · p. 16](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L1316-L1322)|[`R65.Stop.Layer.uncapped`](../formal/RP/SF165/Stop/Qualify.lean#L106-L119)|
|[Lemma 5.7](../paper.pdf#page=27)|[Second point](../paper.tex#L2096-L2099)|[10 · p. 19](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L1484-L1487)|[`R65.Stop.Body.universal`](../formal/RP/SF165/Stop/GateProof.lean#L68-L80)|
|[Proposition 5.8](../paper.pdf#page=29)|[Stopping](../paper.tex#L2261-L2265)|[11 · p. 20](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L1631-L1634)|[`R65.Journal.trialMean_bound`](../formal/RP/SF165LP/MeanBound.lean#L45-L70)|
|[Proposition 6.1](../paper.pdf#page=31)|[A common refund](../paper.tex#L2397-L2412)|[15 · p. 27](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L2163-L2178)|[`R65.Ledger.Fixed.all`](../formal/RP/SF165/Ledger/FixedPay.lean#L20-L54)|
|[Lemma 6.2](../paper.pdf#page=33)|[Simultaneous rounding](../paper.tex#L2567-L2579)|[16 · p. 29](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L2287-L2299)|[`R65.Sale.Pack.universal`](../formal/RP/SF165/Sale/UniformBound.lean#L44-L58)|
|[Lemma 6.3](../paper.pdf#page=34)|[Pricing a binary space](../paper.tex#L2660-L2667)|[13 · p. 23](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L1835-L1842)|[`R67.Lift.sound`](../formal/RP/SF167/RankMenu.lean#L41-L45)|
|[Lemma 6.4](../paper.pdf#page=34)|[Simultaneous lists](../paper.tex#L2696-L2707)|[14 · p. 25](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L1966-L1977)|[`Tickets.weighted_correct`](../formal/RP/Ticket/Weighted.lean#L22-L34)|
|[Lemma 6.5](../paper.pdf#page=37)|[Compatibility](../paper.tex#L2911-L2914)|[17 · p. 31](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L2426-L2429)|[`R67.Era.same_last`](../formal/RP/SF167/ClosingSide.lean#L55-L78)|
|[Lemma 6.6](../paper.pdf#page=37)|[Sparsity](../paper.tex#L2950-L2962)|[18 · p. 31](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L2466-L2478)|[`R67.Net.user_code`](../formal/RP/SF167/Cographic.lean#L145-L159)|
|[Lemma 6.7](../paper.pdf#page=38)|[Simultaneous deletion](../paper.tex#L2991-L2999)|[19 · p. 32](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L2499-L2507)|[`R67.Net.Receipts.select`](../formal/RP/SF167/VoucherInvoice.lean#L55-L137)|
|[Lemma 7.1](../paper.pdf#page=41)|[Removing auxiliary edges](../paper.tex#L3267-L3270)|[20 · p. 34](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L2696-L2699)|[`R65.Supply.Provisional.compensate`](../formal/RP/SF165/Supply/Collision.lean#L103-L136)|
|[Proposition 7.2](../paper.pdf#page=42)|[Physical comparison](../paper.tex#L3382-L3392)|[21 · p. 36](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L2811-L2821)|[`R65.Supply.Pins.Denied.joint`](../formal/RP/SF165/Supply/Physical.lean#L116-L136)|
|[Lemma 7.3](../paper.pdf#page=44)|[Simultaneous response](../paper.tex#L3545-L3559)|[25 · p. 52](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L4073-L4087)|[`R65.Smooth.Market.shifted`](../formal/RP/SF165/Joint/Transfer.lean#L56-L67)|
|[Lemma 8.1](../paper.pdf#page=49)|[Loss in separating meetings](../paper.tex#L3964-L3971)|[27 · p. 61](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L4798-L4805)|[`R67.Era.Season.global_debit`](../formal/RP/SF167/ChargeBranches.lean#L43-L66)|
|[Proposition 8.2](../paper.pdf#page=53)|[Shared cost](../paper.tex#L4285-L4297)|[28 · p. 64](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L5043-L5055)|[`R65.Supply.Period.combined`](../formal/RP/SF165/Supply/Integrated.lean#L61-L68)|
|[Proposition 8.3](../paper.pdf#page=55)|[Pure positions](../paper.tex#L4433-L4452)|[31 · p. 71](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L5605-L5624)|[`R65.Ledger.Round.sole`](../formal/RP/SF165/Ledger/BasicDays.lean#L64-L73)|
|[Proposition 8.4](../paper.pdf#page=55)|[Mixed positions](../paper.tex#L4467-L4486)|[32 · p. 72](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L5637-L5656)|[`R65.Stop.Mixed.complete`](../formal/RP/SF165/Stop/Mixed/Complete.lean#L75-L76)|
|[Lemma 9.1](../paper.pdf#page=56)|[Group payment](../paper.tex#L4527-L4533)|[42 · p. 88](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L6977-L6983)|[`R65.Ledger.Round.all_charges`](../formal/RP/SF165/Ledger/Seating.lean#L91-L95)|
|[Lemma B.1](../paper.pdf#page=63)|[Common edge capacities](../paper.tex#L5197-L5211)|[22 · p. 36](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L2885-L2899)|[`R65.Supply.Transport.Frame.weighted_cuts`](../formal/RP/SF165/Supply/Flow.lean#L114-L128)|
|[Lemma B.2](../paper.pdf#page=67)|[Realization](../paper.tex#L5497-L5508)|[23 · p. 40](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L3181-L3192)|[`R65.Supply.Sale.Dispatch.route_run`](../formal/RP/SF165/Supply/Routes.lean#L352-L386)|
|[Lemma B.3](../paper.pdf#page=73)|[Local concentration](../paper.tex#L6013-L6020)|[24 · p. 47](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L3704-L3711)|[`R65.Supply.Net.Source.priced`](../formal/RP/SF165/Supply/Carrier.lean#L410-L434)|
|[Lemma C.1](../paper.pdf#page=80)|[Price certificate](../paper.tex#L6581-L6588)|[26 · p. 57](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L4491-L4497)|[`R65.Rate.Atlas.action_paid`](../formal/RP/SF165/Rate/Payment.lean#L74-L76)|
|[Lemma D.1](../paper.pdf#page=85)|[Two uses of the same support](../paper.tex#L7039-L7047)|[29 · p. 67](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L5267-L5275)|[`R65.Supply.Pins.Relay.joint`](../formal/RP/SF165/Supply/RelayFunds.lean#L134-L141)|
|[Lemma D.2](../paper.pdf#page=86)|[Activating names](../paper.tex#L7121-L7123)|[30 · p. 68](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L5348-L5350)|[`R65.Supply.Pins.Relay.activate`](../formal/RP/SF165/Supply/Sparse.lean#L40-L48)|
|[Lemma E.1](../paper.pdf#page=90)|[Additional coordinates](../paper.tex#L7457-L7468)|[33 · p. 73](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L5769-L5780)|[`R65.Test.joint`](../formal/RP/SF165/Ledger/Triple.lean#L64-L90)|
|[Lemma E.2](../paper.pdf#page=91)|[Parity test](../paper.tex#L7537-L7544)|[34 · p. 74](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L5843-L5850)|[`R65.Rate.Graph.even_law`](../formal/RP/SF165/Rate/Graph/EvenHull.lean#L17-L33)|
|[Lemma E.3](../paper.pdf#page=92)|[Public bit](../paper.tex#L7660-L7667)|[35 · p. 75](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L5950-L5957)|[`R65.Supply.Bias.collect`](../formal/RP/SF165/Supply/Bias/Final.lean#L32-L40)|
|[Lemma E.4](../paper.pdf#page=93)|[Internal bridges](../paper.tex#L7785-L7795)|[36 · p. 77](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L6072-L6082)|[`R65.Rate.Graph.Code.open_bridge`](../formal/RP/SF165/Rate/Graph/Prices.lean#L127-L141)|
|[Lemma E.5](../paper.pdf#page=94)|[Port ranks](../paper.tex#L7849-L7860)|[37 · p. 78](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L6133-L6144)|[`R65.Rate.Graph.four_ports`](../formal/RP/SF165/Rate/Graph/Quarter.lean#L65-L72)|
|[Lemma E.6](../paper.pdf#page=96)|[Joint income](../paper.tex#L7990-L7998)|[38 · p. 79](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L6275-L6283)|[`R65.Rate.Graph.View.trading`](../formal/RP/SF165/Rate/Graph/Trading.lean#L48-L61)|
|[Lemma E.7](../paper.pdf#page=97)|[Three vectors](../paper.tex#L8075-L8083)|[39 · p. 80](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L6350-L6358)|[`R65.Rate.Graph.Code.bare_triple`](../formal/RP/SF165/Rate/Graph/BareTriple.lean#L44-L72)|
|[Lemma E.8](../paper.pdf#page=97)|[Two actual crossings](../paper.tex#L8113-L8122)|[40 · p. 81](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L6394-L6403)|[`R65.Rate.Graph.View.quote_double`](../formal/RP/SF165/Rate/Graph/DoubleQuote.lean#L16-L52)|
|[Lemma E.9](../paper.pdf#page=98)|[Crossing payments](../paper.tex#L8197-L8208)|[41 · p. 82](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L6468-L6479)|[`R65.Supply.Fuel.firing`](../formal/RP/SF165/Supply/Fuel/Final.lean#L42-L49)|
|[Proposition F.1](../paper.pdf#page=105)|[Uniform implementation](../paper.tex#L8771-L8780)|[43 · p. 91](https://github.com/LamKappa/research-results/blob/03d4fbccdef1dbe5c5ece6f3e296a72478c46071/results/steiner-forests/integer-optimum/paper.tex#L7224-L7232)|[`R65.execution`](../formal/RP/SF165/App/Forest.lean#L11-L18)|

## Scope and supporting steps

### Theorem 1.1 · Deterministic forest and cost-dependent relaxation

One deterministic program returns the forest answer and this sparse cost-dependent relaxation on all valid inputs. Infeasibility agrees. A binary vector lifts exactly when its edge set serves all the prescribed pairs. Every real feasible point bounds the cost of the same output forest at 16563/10000 times the objective. Both real LP minima have rational minimizers. The input support gives the ordinary cut bound.

One fixed construction before the input. The sum of the numbers of rows, variable term occurrences in the rows and objective, and distinct columns is at most a constant times the square of one plus the two list lengths. Polynomial bit time includes both transfers. The separate serialization and uniqueness guarantee is for fixed graph dimensions.

Stronger benchmark. The first version gave the integer guarantee for this solver. The new theorem includes the LP construction, its binary projection and fractional bound.

Joint proof path · [`R65.Journal.steiner_forest`](../formal/RP/SF165LP/Result.lean#L44-L57) · [`R65.Journal.ratio`](../formal/RP/SF165LP/Result.lean#L25-L33) · [`R65.Journal.guarantee`](../formal/RP/SF165LP/Result.lean#L17-L21) · [`R65.Journal.binary_projection`](../formal/RP/SF165LP/Result.lean#L37-L40) · [`R65.Journal.write_matrix`](../formal/RP/SF165LP/Result.lean#L60-L67) · [`R65.Journal.all_executions`](../formal/RP/SF165LP/Termination.lean#L59-L77) · [`R65.Journal.Quality`](../formal/RP/SF165LP/Quality.lean#L25-L37) · [`R65.Journal.Relaxation`](../formal/RP/SF165LP/Quality.lean#L14-L23)

Separate forest guarantee or earlier comparison · [`R65.steiner_forest`](../formal/Candidate.lean#L15-L28) · [`R65.optimum`](../formal/Candidate.lean#L30-L36) · [`R65.complete`](../formal/Candidate.lean#L38-L38) · [`R65.execution`](../formal/RP/SF165/App/Forest.lean#L11-L18)

### Lemma 2.1 · Deletion test

For a real purchase, injectivity of the realized masks on a space containing all deleted labels suffices for completion. Collision filtering gives the required joint measurement on surviving claims.

A comparison in the deterministic proof. It does not give the program an optimal forest, a partition, a probability sampler or a separate optimization oracle.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R67.Net.retire`](../formal/RP/SF167/Parity.lean#L122-L142) · [`R67.Net.can_redeem`](../formal/RP/SF167/PhysicalPrice.lean#L120-L125) · [`R67.Bid.joint`](../formal/RP/SF167/Bids.lean#L73-L93) · [`R67.Bid.secured`](../formal/RP/SF167/Pooling.lean#L58-L63)

### Proposition 3.1 · Common comparison

For each inclusion-minimal completion choose one common charge and one bounded refund vector before all child slots. Each slot leaves a subset completing its own enlarged prefix. The witness does not have to be the same subset for different slots.

The node uses public finite searches and list operations with fixed constants. The full polynomial bound includes their actual composition in Appendix F. The comparison completion occurs only in the proof.

The estimates at one minimal completion give a common parent witness for the LP. The child edge subsets can differ by slot.

Joint proof path · [`R65.Journal.Comparison.residuals`](../formal/RP/SF165LP/Terms.lean#L40-L49) · [`R65.Journal.joint_terms`](../formal/RP/SF165LP/Certified.lean#L22-L50) · [`R65.Journal.compare`](../formal/RP/SF165LP/Compare.lean#L12-L31) · [`R65.Journal.nonneg_award`](../formal/RP/SF165LP/Certified.lean#L12-L15)

### Proposition 3.2 · One decision

The local decrease with margin holds for arbitrary nonnegative child budgets satisfying the refund constraints. The stopped cost is bounded by the mean charge. No assumption identifies the budgets with exact child optima.

The node uses public finite searches and list operations with fixed constants. The full polynomial bound includes their actual composition in Appendix F. The comparison completion occurs only in the proof.

The formal local comparison uses arbitrary compatible rational budgets. Fixed purchases and slots give rational affine inequalities, so the same bound holds for real budgets by the rational reduction in the proof guide.

Joint proof path · [`R65.Public.compare_all`](../formal/RP/SF165/Public/Frame.lean#L53-L62) · [`R65.Ledger.pays_all`](../formal/RP/SF165/Ledger/Budgeted.lean#L65-L71) · [`R65.Journal.Comparison.decision`](../formal/RP/SF165LP/Terms.lean#L78-L93) · [`R65.Journal.balance`](../formal/RP/SF165LP/Pooling.lean#L69-L80) · [`R65.Journal.one_level`](../formal/RP/SF165LP/Layers.lean#L16-L43) · [`R65.Journal.Comparison.levels`](../formal/RP/SF165LP/Layers.lean#L49-L72) · [`R65.Journal.Comparison.fractional`](../formal/RP/SF165LP/Layers.lean#L74-L81)

Separate forest guarantee or earlier comparison · [`R65.App.approved`](../formal/RP/SF165/App/Combine.lean#L39-L60) · [`R65.Offer.combine`](../formal/RP/SF165/Core/Recursion.lean#L79-L86) · [`R65.uniform_drift`](../formal/RP/SF165/Core/Drift.lean#L32-L39)

### Lemma 4.1 · Replay

Replay a trial in the recorded edge order. Reverse deletion gives a real completion bounded by its real price, link prices and component maxima. The empty trial supplies the ordinary factor-two starting estimate.

The trial search is deterministic with fixed time and size parameters. It enumerates the finite law and keeps the cheapest real delivery. Expectations are internal estimates.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R67.Net.replay_result`](../formal/RP/SF167/Replay.lean#L82-L98) · [`R67.Net.trial_delivery`](../formal/RP/SF167/TrialReplay.lean#L70-L83) · [`R67.Net.ordinaryUpper`](../formal/RP/SF167/Replay.lean#L104-L106)

### Lemma 4.2 · Group identity

The historical groups obtained from the comparison links contain all pending owners of a block. Twice their integrated count is the comparison value and is at most the ordinary duration.

A comparison in the deterministic proof. It does not give the program an optimal forest, a partition, a probability sampler or a separate optimization oracle.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R67.Net.group_rank`](../formal/RP/SF167/Groups.lean#L59-L71) · [`R67.Net.group_volume`](../formal/RP/SF167/Groups.lean#L50-L57) · [`R65.Public.setup`](../formal/RP/SF165/Public/Scene.lean#L33-L57) · [`R65.Public.compare_all`](../formal/RP/SF165/Public/Frame.lean#L53-L62)

### Lemma 5.1 · Discounted replay

A rank and path witness for each lowered point permits discounted component maxima in the delivery bound. The real delivery is still tested on every name.

The trial search is deterministic with fixed time and size parameters. It enumerates the finite law and keeps the cheapest real delivery. Expectations are internal estimates.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R65.Stop.retained`](../formal/RP/SF165/Stop/Replay.lean#L57-L82) · [`R65.Stop.deliver`](../formal/RP/SF165/Stop/Replay.lean#L117-L130) · [`R65.Stop.rests`](../formal/RP/SF165/Stop/Program.lean#L73-L78)

### Lemma 5.2 · Two prescribed vertices

For the stated finite rooted search, unrooted or rooted improvement is allowed. Otherwise all trees through the pin satisfy the loss bound. The formal calculation uses the two-terminal tables and the leaf reduction.

The trial search is deterministic with fixed time and size parameters. It enumerates the finite law and keeps the cheapest real delivery. Expectations are internal estimates.

Use the two prescribed vertices, the unrooted test on a stored tree, pruning and the leaf reduction. Polynomial time is for the fixed scan parameters.

Joint proof path · [`R65.Stop.Leaf.test_bound`](../formal/RP/SF165/Stop/NoHit.lean#L17-L49) · [`R67.Net.Band.two_ports`](../formal/RP/SF167/BandChain.lean#L15-L45) · [`R67.Net.Band.final_chain`](../formal/RP/SF167/BandChain.lean#L49-L72) · [`R67.Net.Band.Desk.print_spec`](../formal/RP/SF167/DeskPush.lean#L74-L95) · [`R65.Stop.Leaf.failed_at`](../formal/RP/SF165/Stop/Probe.lean#L79-L94) · [`R65.Stop.Fast.Market.select`](../formal/RP/SF165/Stop/FastShop.lean#L79-L92)

### Lemma 5.3 · Discrete arrivals

At every true state the finite law has the specified one-key hit and two-key miss bounds. Signed comparison prices imply the batch-cost inequality. Probabilities are used in the proof of a deterministic enumeration.

The trial search is deterministic with fixed time and size parameters. It enumerates the finite law and keeps the cheapest real delivery. Expectations are internal estimates.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R65.Stop.Units.Auction.Record.finish`](../formal/RP/SF165/Stop/Register.lean#L136-L144) · [`R65.Stop.Units.Auction.Rules.marginal`](../formal/RP/SF165/Stop/Batch.lean#L90-L95) · [`R65.Stop.Units.Auction.Rules.joint`](../formal/RP/SF165/Stop/Batch.lean#L97-L101) · [`R65.Stop.Units.Auction.Rules.batch_bill`](../formal/RP/SF165/Stop/BatchBound.lean#L54-L62) · [`R65.Stop.Domain.joint`](../formal/RP/SF165/Stop/Family.lean#L63-L72) · [`R65.Stop.Fast.Market.batch`](../formal/RP/SF165/Stop/FastBatch.lean#L62-L73) · [`R65.Journal.mean_ready`](../formal/RP/SF165LP/MeanReady.lean#L54-L60) · [`R65.Journal.trialMean_eval`](../formal/RP/SF165LP/MeanBound.lean#L19-L28)

### Lemma 5.4 · Degree budget

The channel and winner counts give a nonnegative degree surplus and a lower bound on total last-leaf credit. The formal scan uses a common rational mesh.

A comparison in the deterministic proof. It does not give the program an optimal forest, a partition, a probability sampler or a separate optimization oracle.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R65.Stop.Cut.Scan.total`](../formal/RP/SF165/Stop/Survival.lean#L98-L108) · [`R65.Stop.Cut.Scan.census`](../formal/RP/SF165/Stop/Degrees.lean#L76-L86) · [`R65.Stop.Cut.Scan.leaf_tail`](../formal/RP/SF165/Stop/Degrees.lean#L88-L90)

### Lemma 5.5 · A suffix of a scan

For a qualifying vertex the integrated vacancy on a suffix up to the original second prize is at most half of the suffix length. Empty suffixes give zero.

A comparison in the deterministic proof. It does not give the program an optimal forest, a partition, a probability sampler or a separate optimization oracle.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R65.Stop.Cut.Scan.double_cut`](../formal/RP/SF165/Stop/Double.lean#L62-L78) · [`R65.Stop.Cut.Scan.suffix`](../formal/RP/SF165/Stop/Suffix.lean#L65-L98)

### Lemma 5.6 · Sharing the cost of the links

The simultaneous comparison and the protected interval partition give the displayed bound on the first deficit. The formal proof combines pointwise and suffix estimates, including ties.

A comparison in the deterministic proof. It does not give the program an optimal forest, a partition, a probability sampler or a separate optimization oracle.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R65.Stop.Layer.uncapped`](../formal/RP/SF165/Stop/Qualify.lean#L106-L119) · [`R65.Stop.Layer.persists`](../formal/RP/SF165/Stop/Qualify.lean#L133-L140) · [`R65.Stop.Layer.combined`](../formal/RP/SF165/Stop/Global.lean#L23-L34) · [`R65.Stop.Field.same_charge`](../formal/RP/SF165/Stop/Account.lean#L55-L63) · [`R65.Stop.Layer.total_vacancy`](../formal/RP/SF165/Stop/VacancyBill.lean#L76-L82)

### Lemma 5.7 · Second point

For a stable tree with a possibly paid maximum, the remaining steps admit the stated expected increment. Equivalently the suffix gain is bounded from below relative to the singleton budget. A deterministic choice of surviving tails suffices.

A comparison in the deterministic proof. It does not give the program an optimal forest, a partition, a probability sampler or a separate optimization oracle.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R65.Stop.Body.universal`](../formal/RP/SF165/Stop/GateProof.lean#L68-L80) · [`R65.Stop.Offer.Splice.step`](../formal/RP/SF165/Stop/CutMenu.lean#L63-L91) · [`R65.Stop.Offer.Splice.bound`](../formal/RP/SF165/Stop/Splice.lean#L43-L59) · [`R65.Stop.Offer.Stable.bound`](../formal/RP/SF165/Stop/Splice.lean#L68-L89) · [`R65.Stop.blend`](../formal/RP/SF165/Stop/GateAlgebra.lean#L54-L68)

### Proposition 5.8 · Stopping

The mean final trial charge before replay satisfies the stated stopping estimate for every inclusion-minimal completion. The minimum replay cost is bounded by that mean. The discretization error is included exactly once.

The trial search is deterministic with fixed time and size parameters. It enumerates the finite law and keeps the cheapest real delivery. Expectations are internal estimates.

Strengthened before taking a minimum. The former conclusion for the cheapest replay follows.

Joint proof path · [`R65.Clock.stopping`](../formal/RP/SF165/Core/Telescope.lean#L92-L102) · [`R65.Clock.check`](../formal/RP/SF165/Core/Numeric.lean#L11-L48) · [`R65.finishClock`](../formal/RP/SF165/Core/Drift.lean#L12-L28) · [`R65.Journal.mean_bound`](../formal/RP/SF165LP/MeanBound.lean#L79-L109) · [`R65.Journal.trialMean_bound`](../formal/RP/SF165LP/MeanBound.lean#L45-L70) · [`R65.Journal.trialMean_eval`](../formal/RP/SF165LP/MeanBound.lean#L19-L28)

Separate forest guarantee or earlier comparison · [`R65.Stop.complete`](../formal/RP/SF165/Stop/Complete.lean#L19-L44) · [`R65.App.stopped`](../formal/RP/SF165/App/SettledStop.lean#L15-L17)

### Proposition 6.1 · A common refund

For a fixed minimal completion, one refund vector works for every indexed batch of successful orders and the public response at each failure. No unknown comparison enters the price updates.

The node uses public finite searches and list operations with fixed constants. The full polynomial bound includes their actual composition in Appendix F. The comparison completion occurs only in the proof.

The comparator may be any inclusion-minimal completion. Earlier printed wording specialized it to an optimal one.

Joint proof path · [`R65.Rebate.usable`](../formal/RP/SF165/Ledger/Coupon.lean#L89-L95) · [`R65.Ledger.Fixed.all`](../formal/RP/SF165/Ledger/FixedPay.lean#L20-L54) · [`R65.Ledger.Receipt.valid`](../formal/RP/SF165/Ledger/Receipt.lean#L33-L56) · [`R65.Ledger.pays_all`](../formal/RP/SF165/Ledger/Budgeted.lean#L65-L71) · [`R65.Smooth.Market.shifted`](../formal/RP/SF165/Joint/Transfer.lean#L56-L67) · [`R65.income_ledger`](../formal/RP/SF165/App/Theorem.lean#L10-L12) · [`R65.Journal.joint_terms`](../formal/RP/SF165LP/Certified.lean#L22-L50) · [`R65.Journal.Comparison.residuals`](../formal/RP/SF165LP/Terms.lean#L40-L49)

### Lemma 6.2 · Simultaneous rounding

The coordinate-by-coordinate rounding of the order slots is valid simultaneously for all permitted refunds and residual budgets. Distinct order indices may have identical physical support.

The node uses public finite searches and list operations with fixed constants. The full polynomial bound includes their actual composition in Appendix F. The comparison completion occurs only in the proof.

For the full error before simplification, combine the universal rounding inequality with the sum of the per-slot bounds. The local hypothesis is independent of any parent lower bound. See the transfer argument in the proof guide.

Joint proof path · [`R65.Sale.Pack.start_bound`](../formal/RP/SF165/Sale/Compression.lean#L155-L175) · [`R65.Sale.Pack.universal`](../formal/RP/SF165/Sale/UniformBound.lean#L44-L58) · [`Tempo.Joint.Public.purchase65`](../formal/RP/SF165/Sale/Dispatch.lean#L79-L84) · [`R65.Journal.single_slot`](../formal/RP/SF165LP/Pooling.lean#L24-L43) · [`R65.Journal.all_slots`](../formal/RP/SF165LP/Pooling.lean#L46-L67) · [`R65.Journal.stop_irrelevant`](../formal/RP/SF165LP/Orders.lean#L9-L15) · [`R65.Journal.same_slots`](../formal/RP/SF165LP/Orders.lean#L22-L30)

Separate forest guarantee or earlier comparison · [`R65.Sale.point`](../formal/RP/SF165/Sale/Pool.lean#L60-L80) · [`R65.Sale.pooled`](../formal/RP/SF165/Sale/Fund.lean#L34-L55)

### Lemma 6.3 · Pricing a binary space

For each space generated by at most the fixed rank limit of public rows, the lifted search is sound and includes a least-price detecting set. Failure bounds every eligible order. The tests preserve original edge identity.

The input search is deterministic and polynomial for the fixed rank, list, geometric and memory limits. Feasible purchases use real edge indices. Hidden materials and charging witnesses are comparison objects.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R67.Lift.sound`](../formal/RP/SF167/RankMenu.lean#L41-L45) · [`R67.Lift.complete`](../formal/RP/SF167/RankMenu.lean#L47-L55) · [`R67.Lift.offers_exact`](../formal/RP/SF167/RankMenu.lean#L65-L81) · [`R65.Supply.rank_miss`](../formal/RP/SF165/Supply/Rank.lean#L84-L108) · [`R65.Supply.Cost.liftMenu`](../formal/RP/SF165/Supply/RankTime.lean#L104-L111) · [`R65.Supply.Cost.rankSale`](../formal/RP/SF165/Supply/RankTime.lean#L146-L156)

### Lemma 6.4 · Simultaneous lists

A binary matrix of fixed column incidence bound has a deterministic family of short lists with the stated omission bound and simultaneous faithfulness for every retained subset. The cost is polynomial for fixed list parameters.

The input search is deterministic and polynomial for the fixed rank, list, geometric and memory limits. Feasible purchases use real edge indices. Hidden materials and charging witnesses are comparison objects.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`Tickets.weighted_correct`](../formal/RP/Ticket/Weighted.lean#L22-L34) · [`Tickets.schedule_length`](../formal/RP/Ticket/Schedule.lean#L55-L56) · [`Tickets.schedule_rate`](../formal/RP/Ticket/Schedule.lean#L61-L79) · [`Tickets.faithful_set`](../formal/RP/Ticket/Matrix.lean#L44-L55) · [`Tickets.all_subsets`](../formal/RP/Ticket/Matrix.lean#L72-L91) · [`Tempo.Joint.Ready.namedPages`](../formal/RP/SF167/SyncCall.lean#L252-L272)

### Lemma 6.5 · Compatibility

A recipient intersecting a priority signature with a separate two-crossing record is one of its two actual side labels. Both the priority and the private interval conditions are used.

A comparison in the deterministic proof. It does not give the program an optimal forest, a partition, a probability sampler or a separate optimization oracle.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R67.Era.same_last`](../formal/RP/SF167/ClosingSide.lean#L55-L78) · [`R65.Rebate.consistent`](../formal/RP/SF165/Ledger/Payees.lean#L81-L87) · [`R65.Ledger.Fixed.label_choice`](../formal/RP/SF165/Ledger/Fixed.lean#L43-L52)

### Lemma 6.6 · Sparsity

For either tree-path system under the specified quotients and restrictions, the number of distinct nonzero rows is bounded by the stated multiples of rank. The formal proof uses a graph representation of dependencies.

A comparison in the deterministic proof. It does not give the program an optimal forest, a partition, a probability sampler or a separate optimization oracle.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R67.Net.user_code`](../formal/RP/SF167/Cographic.lean#L145-L159) · [`R67.Hierarchy.code`](../formal/RP/SF167/PublicRank.lean#L15-L23) · [`R67.PotentialCode.kernel_count`](../formal/RP/SF167/SparseCode.lean#L99-L154) · [`R67.PotentialCode.sparse`](../formal/RP/SF167/SparseCode.lean#L156-L163) · [`R67.Hierarchy.sparse`](../formal/RP/SF167/PublicRank.lean#L25-L47)

### Lemma 6.7 · Simultaneous deletion

A measurement faithful on the surviving span suffices to release the fixed amounts simultaneously. The proof uses reservation, greedy selection in a quotient and replacement of each reserved sum by one side before restoring the demands.

A comparison in the deterministic proof. It does not give the program an optimal forest, a partition, a probability sampler or a separate optimization oracle.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R67.Net.Receipts.select`](../formal/RP/SF167/VoucherInvoice.lean#L55-L137) · [`R67.escrow_faithful`](../formal/RP/SF167/Reserve.lean#L42-L58) · [`R67.Wide.third_combine`](../formal/RP/SF167/ThirdSelect.lean#L15-L61) · [`R67.Net.redeem`](../formal/RP/SF167/PhysicalPrice.lean#L46-L77) · [`R65.Ledger.Fixed.terms`](../formal/RP/SF165/Ledger/Fixed.lean#L55-L79) · [`R65.Ledger.Fixed.all`](../formal/RP/SF165/Ledger/FixedPay.lean#L20-L54)

### Lemma 7.1 · Removing auxiliary edges

A strict gain in the working graph becomes a certified order on real IDs. Cancel competing claims, compensate a positive substitute and recompute all measurements after auxiliary edges have been removed.

The input search is deterministic and polynomial for the fixed rank, list, geometric and memory limits. Feasible purchases use real edge indices. Hidden materials and charging witnesses are comparison objects.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R65.Supply.Provisional.compensate`](../formal/RP/SF165/Supply/Collision.lean#L103-L136) · [`R65.Supply.Pins.recovered`](../formal/RP/SF165/Supply/Graph.lean#L83-L95) · [`R65.Supply.Pins.verified`](../formal/RP/SF165/Supply/Delivery.lean#L46-L82) · [`R65.Supply.Pins.success`](../formal/RP/SF165/Supply/Delivery.lean#L122-L173)

### Proposition 7.2 · Physical comparison

For the registered comparison with fixed paths, allowed replacement names and residual charges, rejection implies one consistent choice of selected rows and joint charge bound. The formal proof uses the concrete comparison records and the same upper allowance per owner.

The input search is deterministic and polynomial for the fixed rank, list, geometric and memory limits. Feasible purchases use real edge indices. Hidden materials and charging witnesses are comparison objects.

Use a fixed nonnegative rational rate per vertex block in a given comparison. For a proposed charge above the half-rate with no required path crossing, any sole inside endpoint must be close to both ends of the first demand. See the scope note in the proof guide.

Joint proof path · [`R65.Supply.Pins.Denied.joint`](../formal/RP/SF165/Supply/Physical.lean#L116-L136) · [`R65.Supply.Pins.Denied.original`](../formal/RP/SF165/Supply/Physical.lean#L138-L157) · [`R65.Supply.Transport.Frame.earns`](../formal/RP/SF165/Supply/Settlement.lean#L221-L230) · [`R65.Supply.Sale.Certified.combine`](../formal/RP/SF165/Supply/JointOffers.lean#L106-L143) · [`R65.Supply.Sale.Certified.family`](../formal/RP/SF165/Supply/JointOffers.lean#L145-L152)

### Lemma 7.3 · Simultaneous response

The computed mixture gives the same response for all compatible comparisons. Under the stated row inequalities the signed cost is at most $V_0+(\sigma_c+\omega_c)Y$.

The response is deterministic using fixed scans, least maximum closures and exact finite means. The threshold law certifies compatible marginals. Its extra error is accounted for separately.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R65.Smooth.Market.shifted`](../formal/RP/SF165/Joint/Transfer.lean#L56-L67) · [`R65.Smooth.Market.paid`](../formal/RP/SF165/Joint/Budget.lean#L67-L81) · [`R65.Smooth.regret`](../formal/RP/SF165/Joint/Regret.lean#L64-L71) · [`R65.Smooth.Market.common`](../formal/RP/SF165/Joint/Common.lean#L51-L75) · [`Tempo.Joint.FastMarket.reply`](../formal/RP/SF165/Joint/TimeResponse.lean#L46-L50)

### Lemma 8.1 · Loss in separating meetings

The width-three meeting relation permits bounded parts with at most six ε times the comparison cost in lost duration. The formal separating set may include additional rows and still satisfies the same cap.

A comparison in the deterministic proof. It does not give the program an optimal forest, a partition, a probability sampler or a separate optimization oracle.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R67.Era.Season.global_debit`](../formal/RP/SF167/ChargeBranches.lean#L43-L66) · [`R65.Ledger.variable_groups`](../formal/RP/SF165/Ledger/Rescale.lean#L24-L44) · [`R65.Ledger.Rails.budget`](../formal/RP/SF165/Ledger/Schedulers.lean#L47-L56) · [`R65.Ledger.Rails.build`](../formal/RP/SF165/Ledger/Schedulers.lean#L58-L73) · [`R65.Ledger.Rails.thin`](../formal/RP/SF165/Ledger/Orders.lean#L21-L33)

### Proposition 8.2 · Shared cost

For each compatible profile and the same enlarged registers, the combined budget and every faithful measurement with allowed unused crossings obey the two stated bounds. The measurements are for the proof only.

A comparison in the deterministic proof. It does not give the program an optimal forest, a partition, a probability sampler or a separate optimization oracle.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R65.Supply.Period.combined`](../formal/RP/SF165/Supply/Integrated.lean#L61-L68) · [`R65.Supply.Period.limit_eq`](../formal/RP/SF165/Supply/Idle.lean#L116-L119) · [`R65.Supply.Period.measured`](../formal/RP/SF165/Supply/Idle.lean#L123-L128) · [`R65.Supply.Period.idle`](../formal/RP/SF165/Supply/Idle.lean#L130-L134) · [`R65.Supply.Pins.Ordinary.timed`](../formal/RP/SF165/Supply/Timed.lean#L63-L94)

### Proposition 8.3 · Pure positions

For every owner the pure payments give the stated local lower bounds and the integrated inequality with the same advances to mixed records. The formal proof also applies the absent-row adjustment when combining the accounts.

A comparison in the deterministic proof. It does not give the program an optimal forest, a partition, a probability sampler or a separate optimization oracle.

In the two-position case the indicated payment can be taken at the threshold. Surplus in the corresponding lower bound need not be charged. The cost includes the allowance for absent rows.

Joint proof path · [`R65.Ledger.Round.sole`](../formal/RP/SF165/Ledger/BasicDays.lean#L64-L73) · [`R65.Ledger.settle_day`](../formal/RP/SF165/Ledger/Warrant.lean#L42-L74) · [`R65.Ledger.full_book`](../formal/RP/SF165/Ledger/FullBook.lean#L66-L75) · [`R65.Rate.LocalCharge.instant`](../formal/RP/SF165/Rate/LocalCharge/Final.lean#L65-L69) · [`R65.Ledger.daily_net`](../formal/RP/SF165/Ledger/Gather.lean#L76-L90) · [`R65.Ledger.Round.main_entry`](../formal/RP/SF165/Ledger/Origin.lean#L78-L91)

### Proposition 8.4 · Mixed positions

The mixed payments cover the regular, senior and irregular net requirements, using the common cutoff and the same table. Their cost includes the shared error allowance and the same receipt shares as the deletion proof.

A comparison in the deterministic proof. It does not give the program an optimal forest, a partition, a probability sampler or a separate optimization oracle.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R65.Stop.Mixed.complete`](../formal/RP/SF165/Stop/Mixed/Complete.lean#L75-L76) · [`R65.Stop.Mixed.provide`](../formal/RP/SF165/Stop/Mixed/Complete.lean#L45-L73) · [`R65.Stop.Mixed.per_occurrence`](../formal/RP/SF165/Stop/Mixed/Complete.lean#L33-L43) · [`R65.Stop.Mixed.total_budget`](../formal/RP/SF165/Stop/Mixed/Billing.lean#L93-L120)

### Lemma 9.1 · Group payment

The position payments cover the joint award and the signed lifetime adjustments up to the short private intervals and the group errors. Accounting by group uses the same two endpoints throughout each owner's lifetime.

A comparison in the deterministic proof. It does not give the program an optimal forest, a partition, a probability sampler or a separate optimization oracle.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R65.Ledger.Round.all_charges`](../formal/RP/SF165/Ledger/Seating.lean#L91-L95) · [`R65.Ledger.cell_pay`](../formal/RP/SF165/Ledger/TwoPorts.lean#L107-L109) · [`R65.Ledger.integrated`](../formal/RP/SF165/Ledger/Charges.lean#L55-L68) · [`R65.Ledger.senior_room`](../formal/RP/SF165/Ledger/TwoPorts.lean#L78-L93) · [`R65.Ledger.irregular`](../formal/RP/SF165/Ledger/Irregular.lean#L88-L102)

### Lemma B.1 · Common edge capacities

With the specified current lists, permitted charges can be reassigned simultaneously under common capacities and small-scale bounds. Each charged row also has actual return paths. Capacity transfers are proof witnesses.

A comparison in the deterministic proof. It does not give the program an optimal forest, a partition, a probability sampler or a separate optimization oracle.

Use a fixed nonnegative rational rate per vertex block in a given comparison. For a proposed charge above the half-rate with no required path crossing, any sole inside endpoint must be close to both ends of the first demand. See the scope note in the proof guide.

Joint proof path · [`R65.Supply.Transport.Frame.weighted_cuts`](../formal/RP/SF165/Supply/Flow.lean#L114-L128) · [`R65.Supply.Transport.Frame.possible`](../formal/RP/SF165/Supply/Flow.lean#L135-L138) · [`R65.Supply.Transport.Frame.cash_full`](../formal/RP/SF165/Supply/Settlement.lean#L45-L48) · [`R65.Supply.Transport.Frame.cash_limit`](../formal/RP/SF165/Supply/Settlement.lean#L50-L58) · [`R65.Supply.Transport.Frame.endpoint`](../formal/RP/SF165/Supply/Settlement.lean#L84-L95) · [`R65.Supply.Transport.Frame.returns`](../formal/RP/SF165/Supply/Settlement.lean#L98-L120) · [`R65.Supply.Transport.Frame.local_cash`](../formal/RP/SF165/Supply/Settlement.lean#L179-L192)

### Lemma B.2 · Realization

A valid working prefix supports the next table call with the stated debit and merger allowance. Negative pieces and posted task lists have realizations. The formal evaluator also bounds descent and re-entry.

The input search is deterministic and polynomial for the fixed rank, list, geometric and memory limits. Feasible purchases use real edge indices. Hidden materials and charging witnesses are comparison objects.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R65.Supply.Sale.Dispatch.route_run`](../formal/RP/SF165/Supply/Routes.lean#L352-L386) · [`R65.Supply.Sale.Dispatch.routeBy_ok`](../formal/RP/SF165/Supply/Routes.lean#L433-L443) · [`R65.Supply.Sale.Dispatch.up_ok`](../formal/RP/SF165/Supply/Ship.lean#L77-L88) · [`R65.Supply.Sale.Dispatch.alert_ok`](../formal/RP/SF165/Supply/Ship.lean#L154-L178) · [`R65.Supply.Sale.Dispatch.deal`](../formal/RP/SF165/Supply/Dispatch.lean#L396-L402) · [`R65.Supply.Sale.Dispatch.dispatch_ok`](../formal/RP/SF165/Supply/Dispatch.lean#L312-L319)

### Lemma B.3 · Local concentration

For activated rows at or below the chosen scale, the local total duration is controlled by capped edge mass near the set of sites. The proof iterates this estimate over the finite attachment rounds.

A comparison in the deterministic proof. It does not give the program an optimal forest, a partition, a probability sampler or a separate optimization oracle.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R65.Supply.Net.Source.priced`](../formal/RP/SF165/Supply/Carrier.lean#L410-L434) · [`R65.Supply.Net.Source.new_density`](../formal/RP/SF165/Supply/Carrier.lean#L514-L539) · [`R65.Supply.Net.Tower.screen`](../formal/RP/SF165/Supply/Movement.lean#L452-L477)

### Lemma C.1 · Price certificate

Check the stated domain for each row type, including unit exposure fraction on ordinary rows. Conditions on eligibility and the fixed menus are exact. The crossed monetary margins allow the displayed tolerance. The certificate uses upper bounds on the opposing charges.

Fixed rational data and interpolation. Only monetary tests have the stated tolerance. Eligibility is exact. Execution uses the fixed rule without an optimization oracle.

Points to the relocated exact plan restrictions and the tests through the last mixed-width inequality.

Joint proof path · [`R65.Rate.Atlas.action_paid`](../formal/RP/SF165/Rate/Payment.lean#L74-L76) · [`R65.Rate.Atlas.action_posterior`](../formal/RP/SF165/Rate/Strategy.lean#L38-L42) · [`R65.Rate.Cell.paid`](../formal/RP/SF165/Rate/Payment.lean#L55-L67) · [`R65.Rate.margin_polar`](../formal/RP/SF165/Rate/Affine.lean#L57-L64) · [`R65.Rate.Fast.local_sound`](../formal/RP/SF165/Rate/Limits.lean#L111-L123) · [`R65.Rate.Fast.Evidence.sound`](../formal/RP/SF165/Rate/Local.lean#L16-L22)

### Lemma D.1 · Two uses of the same support

At a fixed owner and support the two relay comparisons bound the base, protected crossings and waiting payments plus the maximum of the two aggregate supplements. Discarding an additional nonnegative term gives the printed inequality.

A comparison in the deterministic proof. It does not give the program an optimal forest, a partition, a probability sampler or a separate optimization oracle.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R65.Supply.Pins.Relay.joint`](../formal/RP/SF165/Supply/RelayFunds.lean#L134-L141) · [`R65.Supply.Pins.seeds`](../formal/RP/SF165/Supply/Seeds.lean#L78-L85) · [`R65.Supply.Pins.Relay.transact`](../formal/RP/SF165/Supply/RelayOrder.lean#L122-L146) · [`R65.Supply.Pins.Relay.revenue`](../formal/RP/SF165/Supply/RelayFunds.lean#L107-L120) · [`R65.Supply.Pins.Confined.extra_via`](../formal/RP/SF165/Supply/Inactive.lean#L96-L109)

### Lemma D.2 · Activating names

At the same support the failed rank search pays the other aggregate supplement. The comparison can introduce many temporary names only in the proof, through the reduced linear system.

A comparison in the deterministic proof. It does not give the program an optimal forest, a partition, a probability sampler or a separate optimization oracle.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R65.Supply.Pins.Relay.activate`](../formal/RP/SF165/Supply/Sparse.lean#L40-L48) · [`R65.Supply.Activation.obtain_run`](../formal/RP/SF165/Supply/Run.lean#L60-L64) · [`R65.Supply.Activation.Skeleton.together`](../formal/RP/SF165/Supply/Folds.lean#L107-L116) · [`R65.Supply.Activation.Run.single_loss`](../formal/RP/SF165/Supply/Gain.lean#L37-L48) · [`R65.Supply.Rejects.cut`](../formal/RP/SF165/Supply/Rank.lean#L114-L120)

### Lemma E.1 · Additional coordinates

A simultaneous enlargement by at most twelve coordinates for each other basic row distinguishes the two prescribed pairs under full-vector sum equality. In total at most 25 times the common cutoff names are used.

A comparison in the deterministic proof. It does not give the program an optimal forest, a partition, a probability sampler or a separate optimization oracle.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R65.Test.joint`](../formal/RP/SF165/Ledger/Triple.lean#L64-L90) · [`R65.Ledger.all_tests`](../formal/RP/SF165/Ledger/Extend.lean#L38-L59) · [`R65.Ledger.registers`](../formal/RP/SF165/Ledger/Extend.lean#L68-L77)

### Lemma E.2 · Parity test

For finite undirected graphs the stated rational odd-subset cut tests give an even-subgraph law. The formal proof derives odd-cut domination internally. The manuscript uses its equivalent signed-cost consequence.

A comparison in the deterministic proof. It does not give the program an optimal forest, a partition, a probability sampler or a separate optimization oracle.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R65.Rate.Graph.even_law`](../formal/RP/SF165/Rate/Graph/EvenHull.lean#L17-L33) · [`R65.Rate.Graph.hull_of`](../formal/RP/SF165/Rate/Graph/EvenHull.lean#L62-L66) · [`R65.Rate.Graph.Ends.joins`](../formal/RP/SF165/Rate/Graph/Join.lean#L13-L39)

### Lemma E.3 · Public bit

For a favored owner the public-row distribution and actual corrected bit yield the first-bit charge, including one signed-pair term per unordered pair. The formal sum over ordered partners carries a factor of one half.

A comparison in the deterministic proof. It does not give the program an optimal forest, a partition, a probability sampler or a separate optimization oracle.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R65.Supply.Bias.collect`](../formal/RP/SF165/Supply/Bias/Final.lean#L32-L40) · [`R65.Supply.Bias.earned_all`](../formal/RP/SF165/Supply/Bias/Expectation.lean#L104-L117) · [`R65.Supply.Bias.public_code`](../formal/RP/SF165/Supply/Bias/Public.lean#L57-L71) · [`R65.Supply.Bias.faithful_basic`](../formal/RP/SF165/Supply/Bias/Witness.lean#L32-L34)

### Lemma E.4 · Internal bridges

In the graph of the restricted edge labels there is a bit reading one on the last label with the stated probabilities on boundaries, bridges, strong and remaining internal edges. The measured weights are on the actual original edges.

A comparison in the deterministic proof. It does not give the program an optimal forest, a partition, a probability sampler or a separate optimization oracle.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R65.Rate.Graph.Code.open_bridge`](../formal/RP/SF165/Rate/Graph/Prices.lean#L127-L141) · [`R65.Rate.Graph.View.open_bridge`](../formal/RP/SF165/Rate/Graph/Single.lean#L16-L32) · [`R65.Rate.Graph.physical_code`](../formal/RP/SF165/Rate/Graph/Source.lean#L55-L63)

### Lemma E.5 · Port ranks

The ordinary and port-restricted rank inequalities hold for the stated sets after quotienting by all boundaries. The joint estimate requires the one-port choice and distinct classes modulo the designated subspace. The formal rank bound needs only the inequality direction of the intermediate dimension calculation.

A comparison in the deterministic proof. It does not give the program an optimal forest, a partition, a probability sampler or a separate optimization oracle.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R65.Rate.Graph.four_ports`](../formal/RP/SF165/Rate/Graph/Quarter.lean#L65-L72) · [`R65.Rate.Graph.joint_rank`](../formal/RP/SF165/Rate/Graph/JointRank.lean#L52-L79)

### Lemma E.6 · Joint income

Under the stated protected-space hypothesis the single-bit and multibit income estimates hold for the same edge weights. The extension uses a weighted choice of independent classes and preserves the assigned boundary constraints.

A comparison in the deterministic proof. It does not give the program an optimal forest, a partition, a probability sampler or a separate optimization oracle.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R65.Rate.Graph.View.trading`](../formal/RP/SF165/Rate/Graph/Trading.lean#L48-L61) · [`R65.Rate.Graph.View.single_income`](../formal/RP/SF165/Rate/Graph/Ceiling.lean#L62-L66) · [`R65.Rate.Graph.View.ordinary_income`](../formal/RP/SF165/Rate/Graph/Income.lean#L53-L61) · [`R65.Rate.Graph.View.joint_income`](../formal/RP/SF165/Rate/Graph/Income.lean#L63-L71) · [`R65.Ledger.ceiling`](../formal/RP/SF165/Ledger/Fair.lean#L112-L123)

### Lemma E.7 · Three vectors

For a triple of actual nonroot directions summing to the root, the block and boundary classification yields the stated price-relevant alternatives. The geometric cases are separate declarations. The combined application uses outside requests with fixed opposite ports.

A comparison in the deterministic proof. It does not give the program an optimal forest, a partition, a probability sampler or a separate optimization oracle.

The vectors are nonzero edge vectors of the restricted graph. Use the boundary-coordinate argument with the port opposite the requested edge as specified in Appendix E.3.5.

Joint proof path · [`R65.Rate.Graph.Code.bare_triple`](../formal/RP/SF165/Rate/Graph/BareTriple.lean#L44-L72) · [`R65.Rate.Graph.Code.wall_pair`](../formal/RP/SF165/Rate/Graph/WallTriple.lean#L18-L47) · [`R65.Rate.Graph.Code.single_wall`](../formal/RP/SF165/Rate/Graph/WallTriple.lean#L55-L68) · [`R65.Rate.Graph.Code.bridge_walls`](../formal/RP/SF165/Rate/Graph/Twin.lean#L62-L76) · [`R65.Rate.Graph.Code.triple`](../formal/RP/SF165/Rate/Graph/Triple.lean#L49-L83)

### Lemma E.8 · Two actual crossings

An outside real direction and two actual projections with the prescribed sum give a free boundary, an admissible port quotation, or the two unused-mass lower bounds of the third alternative. The application needs only the resulting price inequalities.

A comparison in the deterministic proof. It does not give the program an optimal forest, a partition, a probability sampler or a separate optimization oracle.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R65.Rate.Graph.View.quote_double`](../formal/RP/SF165/Rate/Graph/DoubleQuote.lean#L16-L52) · [`R65.Rate.Graph.Code.double_class`](../formal/RP/SF165/Rate/Graph/Twin.lean#L36-L60) · [`R65.Rate.Graph.Code.bridge_class`](../formal/RP/SF165/Rate/Graph/Twin.lean#L78-L93)

### Lemma E.9 · Crossing payments

The same allocation covers the head, gives nonnegative amounts on other rows, gives the stronger outside and nonsingle rates, and covers the complementary two-occurrence test. This uses the actual crossing-label checks.

A comparison in the deterministic proof. It does not give the program an optimal forest, a partition, a probability sampler or a separate optimization oracle.

Retained with the stated hypotheses. The numbering and organization may differ.

Joint proof path · [`R65.Supply.Fuel.firing`](../formal/RP/SF165/Supply/Fuel/Final.lean#L42-L49) · [`R65.Supply.Fuel.head`](../formal/RP/SF165/Supply/Fuel/Head.lean#L97-L109) · [`R65.Supply.Fuel.positive`](../formal/RP/SF165/Supply/Fuel/Private.lean#L48-L56) · [`R65.Supply.Fuel.outer`](../formal/RP/SF165/Supply/Fuel/Private.lean#L83-L91) · [`R65.Supply.Fuel.across`](../formal/RP/SF165/Supply/Fuel/Private.lean#L93-L115)

### Proposition F.1 · Uniform implementation

One fixed program for the forest answer or rejection obeys two polynomial charges on the same trace and admits a five-stack implementation with the stated bit bound.

This proposition concerns the forest output. Section F.6 separately adds the sparse relaxation to the answer. The dedicated binary printer in that section has its own proof.

Names the solver target explicitly. The revised LP printer has a separate program proof.

Joint proof path · [`Tempo.Joint.same_program`](../formal/RP/SF167/SyncBoth.lean#L41-L55) · [`Tempo.Joint.Strong.lowered`](../formal/RP/SF167/SyncFinal.lean#L20-L38) · [`Tempo.Stack.implements`](../formal/RP/Tempo/Lower.lean#L59-L68) · [`Tempo.Stack.stack_transfer`](../formal/RP/Tempo/Five.lean#L15-L22) · [`R65.Journal.served_node`](../formal/RP/SF165LP/Termination.lean#L23-L41) · [`R65.Journal.combined_time`](../formal/RP/SF165LP/Print.lean#L25-L33) · [`R65.Journal.all_executions`](../formal/RP/SF165LP/Termination.lean#L59-L77) · [`R65.Journal.print_time`](../formal/RP/SF165LP/Print.lean#L45-L60) · [`R65.Journal.write_matrix`](../formal/RP/SF165LP/Result.lean#L60-L67)

Separate forest guarantee or earlier comparison · [`R65.execution`](../formal/RP/SF165/App/Forest.lean#L11-L18)
