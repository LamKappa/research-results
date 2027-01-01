# Claims and Lean declarations

The two graphs appear in the joint entry [Exchange.complete](../formal/RP/Exchange/Subcubic.lean#L72). Each item links the statement to the declarations and their dependencies. Check the [input inventory](inputs.json), [complete named index](declarations.json), [axioms](axioms.json) and [verification record](../verification.md).

The results are existence and comparison statements. No algorithmic running time is asserted. The counting proof has no statistical assumption or external numerical certificate.

## thm-physical

**Theorem A. Physical exchanges.** [TeX line 137](../paper.tex#L137) · [PDF page 3](../paper.pdf#page=3)

All real positive tolerances, one fixed density before the size quantifier, arbitrary supports and all added terminal demands. A sequence may delete any number of old edges. Each spoke is counted once per support.

- [`Exchange.complete`](../formal/RP/Exchange/Subcubic.lean#L72)
- [`Exchange.physical_theorem`](../formal/RP/Exchange/Physical.lean#L57)
- [`Exchange.parameters`](../formal/RP/Exchange/Family.lean#L107)
- [`Exchange.sizes`](../formal/RP/Exchange/Family.lean#L115)
- [`Exchange.Family.physical`](../formal/RP/Exchange/Physical.lean#L36)
- [`Exchange.Family.vertices`](../formal/RP/Exchange/Family.lean#L26)
- [`Exchange.vertex_size`](../formal/RP/Exchange/Shape.lean#L47)
- [`Exchange.Diagram.all_connected`](../formal/RP/Exchange/Optimum.lean#L65)
- [`Exchange.Diagram.old_acyclic`](../formal/RP/Exchange/Optimum.lean#L81)
- [`Exchange.Diagram.star_acyclic`](../formal/RP/Exchange/Optimum.lean#L106)
- [`Exchange.Diagram.minimal`](../formal/RP/Exchange/Optimum.lean#L42)
- [`Exchange.Diagram.stars_opt`](../formal/RP/Exchange/Coarsen.lean#L78)
- [`Exchange.Family.high`](../formal/RP/Exchange/Family.lean#L39)
- [`Exchange.Family.pointwise`](../formal/RP/Exchange/Family.lean#L48)
- [`Exchange.Family.strict`](../formal/RP/Exchange/Family.lean#L54)
- [`Exchange.Family.barrier`](../formal/RP/Exchange/Family.lean#L89)
- [`Exchange.Diagram.local_bound`](../formal/RP/Exchange/Locality.lean#L106)
- [`Exchange.count_bill`](../formal/RP/Exchange/Locality.lean#L9)
- [`Exchange.crossing`](../formal/RP/Exchange/Family.lean#L67)
- [`Exchange.from_edges`](../formal/RP/Exchange/Shape.lean#L109)

## thm-metric

**Theorem B. Metric links and path unions.** [TeX line 558](../paper.tex#L558) · [PDF page 8](../paper.pdf#page=8)

Both strict thresholds are the two projections in the short-link lemmas. The abstract test is on the augmented graph. Arbitrarily overlapping physical paths are allowed in a single move. A finite sequence uses additive link costs.

- [`Exchange.complete`](../formal/RP/Exchange/Subcubic.lean#L72)
- [`Exchange.metric_theorem`](../formal/RP/Exchange/Sequences.lean#L98)
- [`Exchange.Family.metric`](../formal/RP/Exchange/Sequences.lean#L88)
- [`Exchange.Family.short_metric`](../formal/RP/Exchange/Links.lean#L128)
- [`Exchange.Family.short_physical`](../formal/RP/Exchange/Links.lean#L104)
- [`Exchange.Family.metric_barrier`](../formal/RP/Exchange/Sequences.lean#L39)
- [`Exchange.changed_spokes`](../formal/RP/Exchange/Sequences.lean#L8)
- [`Exchange.Diagram.cap`](../formal/RP/Exchange/Distance.lean#L104)
- [`Exchange.Diagram.no_discount`](../formal/RP/Exchange/Distance.lean#L110)
- [`Exchange.Bounded.metric`](../formal/RP/Exchange/Distance.lean#L25)
- [`Exchange.Bounded.switch`](../formal/RP/Exchange/Links.lean#L65)
- [`Exchange.restore`](../formal/RP/Exchange/Links.lean#L20)

## thm-trial

**Theorem C. Uniform prizes.** [TeX line 636](../paper.tex#L636) · [PDF page 9](../paper.pdf#page=9)

The terminal component count includes singletons. Stability allows any physical mask and temporary links. The claim concerns the displayed trial function and does not assume or certify an initialization.

- [`Exchange.complete`](../formal/RP/Exchange/Subcubic.lean#L72)
- [`Exchange.Family.trial_result`](../formal/RP/Exchange/Uniform.lean#L96)
- [`Exchange.Family.apart`](../formal/RP/Exchange/Uniform.lean#L81)
- [`Exchange.Family.trial_old`](../formal/RP/Exchange/Trial.lean#L70)
- [`Exchange.Family.trial_profit`](../formal/RP/Exchange/Trial.lean#L108)
- [`Exchange.trial_star`](../formal/RP/Exchange/Trial.lean#L80)
- [`Exchange.Family.trial_bound`](../formal/RP/Exchange/Trial.lean#L41)
- [`Exchange.trial_empty`](../formal/RP/Exchange/Trial.lean#L89)
- [`Exchange.trial_arithmetic`](../formal/RP/Exchange/Trial.lean#L8)
- [`Exchange.penalty_rank`](../formal/RP/Exchange/Penalties.lean#L112)
- [`Exchange.penalty_active`](../formal/RP/Exchange/Penalties.lean#L118)
- [`Exchange.color_price`](../formal/RP/Exchange/Penalties.lean#L81)

## thm-degree

**Theorem D. Maximum degree three.** [TeX line 706](../paper.tex#L706) · [PDF page 10](../paper.pdf#page=10)

Separate graph with scaled physical costs. Each ordered demand has its reverse and a unique partner at a used endpoint. The size bound and cost comparison hold for arbitrarily large orders. The physical, metric and arbitrary realization statements concern one exchange.

- [`Exchange.complete`](../formal/RP/Exchange/Subcubic.lean#L72)
- [`Exchange.Resolved.subcubic`](../formal/RP/Exchange/Subcubic.lean#L31)
- [`Exchange.Resolved.order_le`](../formal/RP/Exchange/SplitGraph.lean#L104)
- [`Exchange.Resolved.order_ge`](../formal/RP/Exchange/SplitGraph.lean#L117)
- [`Exchange.Resolved.degree`](../formal/RP/Exchange/SplitGraph.lean#L63)
- [`Exchange.Resolved.symmetric`](../formal/RP/Exchange/SplitGraph.lean#L32)
- [`Exchange.Resolved.no_loop`](../formal/RP/Exchange/SplitGraph.lean#L38)
- [`Exchange.Resolved.unique`](../formal/RP/Exchange/SplitGraph.lean#L44)
- [`Exchange.Resolved.basic_usable`](../formal/RP/Exchange/SplitTree.lean#L50)
- [`Exchange.Resolved.tree_touches`](../formal/RP/Exchange/SplitTree.lean#L56)
- [`Exchange.Resolved.gap`](../formal/RP/Exchange/SplitMetric.lean#L93)
- [`Exchange.Resolved.split_stable`](../formal/RP/Exchange/SplitCosts.lean#L97)
- [`Exchange.Resolved.escape`](../formal/RP/Exchange/SplitMetric.lean#L113)
- [`Exchange.Resolved.metric_old`](../formal/RP/Exchange/SplitMetric.lean#L63)
- [`Exchange.Resolved.metric_cap`](../formal/RP/Exchange/SplitMetric.lean#L50)
- [`Exchange.Resolved.abstract_escape`](../formal/RP/Exchange/SplitMetric.lean#L118)

## lem-expansion

**Lemma 1. Few repeated arms.** [TeX line 224](../paper.tex#L224) · [PDF page 4](../paper.pdf#page=4)

The finite draw space is a product of permutation groups. The integer union bound excludes every bad set at every size up to the cutoff.

- [`Exchange.expansion`](../formal/RP/Exchange/Expansion.lean#L72)
- [`Exchange.count_into`](../formal/RP/Exchange/Counting.lean#L48)
- [`Exchange.into_le`](../formal/RP/Exchange/Counting.lean#L75)
- [`Exchange.subsets_le`](../formal/RP/Exchange/Counting.lean#L92)
- [`Exchange.hits_count`](../formal/RP/Exchange/Incidence.lean#L79)
- [`Exchange.numerical_bound`](../formal/RP/Exchange/Numerics.lean#L25)
- [`Exchange.bad_bound`](../formal/RP/Exchange/Expansion.lean#L21)
- [`Exchange.geometric`](../formal/RP/Exchange/Expansion.lean#L53)

## lem-prices

**Lemma 2. Ratios and minimality.** [TeX line 323](../paper.tex#L323) · [PDF page 5](../paper.pdf#page=5)

All spokes and a single column connect every terminal.

- [`Exchange.Diagram.minimal`](../formal/RP/Exchange/Optimum.lean#L42)
- [`Exchange.Diagram.stars_opt`](../formal/RP/Exchange/Coarsen.lean#L78)
- [`Exchange.Diagram.optimal`](../formal/RP/Exchange/Optimum.lean#L31)
- [`Exchange.Diagram.extended`](../formal/RP/Exchange/Coarsen.lean#L52)
- [`Exchange.rail_cost`](../formal/RP/Exchange/Coarsen.lean#L23)
- [`Exchange.ratio_nat`](../formal/RP/Exchange/Coarsen.lean#L85)
- [`Exchange.ratio_real`](../formal/RP/Exchange/Coarsen.lean#L103)
- [`Exchange.Family.high`](../formal/RP/Exchange/Family.lean#L39)

## lem-repeat

**Lemma 3. Repeated visits.** [TeX line 390](../paper.tex#L390) · [PDF page 6](../paper.pdf#page=6)

Restricting stars to a subset of spokes and then to nonroot terminal pieces cannot increase the excess.

- [`Exchange.Diagram.repetitions`](../formal/RP/Exchange/Supports.lean#L117)
- [`Exchange.missing_arms`](../formal/RP/Exchange/Supports.lean#L52)
- [`Exchange.Diagram.hubs_active`](../formal/RP/Exchange/Supports.lean#L74)

## lem-arm

**Lemma 4. The cost of a cut arm.** [TeX line 419](../paper.tex#L419) · [PDF page 6](../paper.pdf#page=6)

Nonroot marks give the terminal pieces. The exceptional surcharge has its own indicator.

- [`Exchange.deleted_bound`](../formal/RP/Exchange/ArmCount.lean#L30)
- [`Exchange.early_special_bound`](../formal/RP/Exchange/ArmCount.lean#L77)
- [`Exchange.stem_bound`](../formal/RP/Exchange/ArmCount.lean#L90)
- [`Exchange.attachment`](../formal/RP/Exchange/ArmCount.lean#L112)
- [`Exchange.piece_margin`](../formal/RP/Exchange/Costs.lean#L103)
- [`Exchange.double_margin`](../formal/RP/Exchange/Costs.lean#L115)
- [`Exchange.refund_eq`](../formal/RP/Exchange/Costs.lean#L42)
- [`Exchange.arm_margin`](../formal/RP/Exchange/Costs.lean#L129)

## lem-refund

**Lemma 5. Joint refund.** [TeX line 448](../paper.tex#L448) · [PDF page 7](../paper.pdf#page=7)

Counts a lost root component, including when demands are ignored.

- [`Exchange.special_one`](../formal/RP/Exchange/EmptyRoot.lean#L21)
- [`Exchange.root_lost_load`](../formal/RP/Exchange/EmptyRoot.lean#L52)
- [`Exchange.weighted_arm`](../formal/RP/Exchange/EmptyRoot.lean#L66)
- [`Exchange.roots_paid`](../formal/RP/Exchange/EmptyRoot.lean#L95)
- [`Exchange.Family.freeArms`](../formal/RP/Exchange/Trial.lean#L21)
- [`Exchange.Diagram.special_hubs`](../formal/RP/Exchange/Locality.lean#L71)

## lem-components

**Lemma 6. Rejoining pieces.** [TeX line 475](../paper.tex#L475) · [PDF page 7](../paper.pdf#page=7)

A coloring obtained by merging references supplies the existential count. A coarser coloring suffices. The paper also describes the count using final components themselves.

- [`Exchange.Diagram.no_marooned`](../formal/RP/Exchange/Collapse.lean#L83)
- [`Exchange.Diagram.collapse`](../formal/RP/Exchange/Collapse.lean#L73)
- [`Exchange.Diagram.class_edges`](../formal/RP/Exchange/Collapse.lean#L112)
- [`Exchange.identify`](../formal/RP/Exchange/Collapse.lean#L9)

## lem-chains

**Lemma 7. Forcing chain edges.** [TeX line 774](../paper.tex#L774) · [PDF page 11](../paper.pdf#page=11)

Without spoke connectors the additional pairs force every old chain edge. Connectivity is on the support, with unused new-center vertices excluded.

- [`Exchange.Resolved.basic_forced`](../formal/RP/Exchange/SplitCosts.lean#L23)
- [`Exchange.Resolved.basic_root`](../formal/RP/Exchange/SplitTree.lean#L42)
- [`Exchange.Resolved.tree_touches`](../formal/RP/Exchange/SplitTree.lean#L56)
- [`Exchange.Resolved.class_limit`](../formal/RP/Exchange/SplitTree.lean#L90)
- [`Exchange.Resolved.separate`](../formal/RP/Exchange/SplitTree.lean#L106)
- [`Exchange.Resolved.acyclic`](../formal/RP/Exchange/SplitTree.lean#L127)
- [`Exchange.Resolved.minimal_split`](../formal/RP/Exchange/SplitCosts.lean#L116)
- [`Exchange.Chain.one_break`](../formal/RP/Exchange/Chain.lean#L94)
