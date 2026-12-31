import KSum.LocalSearch

/-!
Exact component count and independent Steiner pricing.

Blocks are arbitrary nonempty subsets of the terminal set, partitioning
it exactly once. A block must be connectible in the original graph.
Its price minimizes over physical edge IDs and unrestricted extra vertices.
Thus a route may use another block's terminal. Each block pays its entire
bill independently. The reverse conversion takes the union, charges each
physical ID once, then cuts to exactly k terminal components.

The graph may be disconnected, may have parallel IDs, loops, and zero
prices. No finiteness assumption on V is needed for the equivalence.
The main statements also cover empty T, k = 0 and k above the terminal
count. Infeasibility is expressed by absence of a solution.
-/
namespace KSum.Partition

variable {V E : Type} [DecidableEq V] [DecidableEq E]

/-- Exact free grouping, with no roots, terminal pairs, or size bounds. -/
structure Feasible (G : Network V E) (T : Finset V) (k : ℕ)
    (P : Finset (Finset V)) : Prop where
  count : P.card = k
  nonempty : ∀ K ∈ P, K.Nonempty
  disjoint : (P : Set (Finset V)).PairwiseDisjoint id
  cover : P.biUnion id = T
  connected : ∀ K ∈ P, ∃ F : Finset E, spans G F K

/-- One connected acyclic support, viewing only the terminals and the
    endpoints of its paid edges as its vertices. Every paid edge is in
    the component of the block. For a singleton the empty support works. -/
structure Tree (G : Network V E) (K : Finset V) (F : Finset E) : Prop where
  nonempty : K.Nonempty
  forest : Physical.Forest G F
  connected : spans G F K
  attached : ∀ e ∈ F, ∃ u ∈ K, Physical.Reach G F u (G.ends e).1

/-- An extra property that a jointly optimal family can satisfy. -/
def Clean (G : Network V E) (T K : Finset V) (A : Finset E) : Prop :=
  ∀ u ∈ K, ∀ v ∈ T, Physical.Reach G A u v → v ∈ K

/-- The physical-to-partition conversion supplies explicit, pairwise
    edge-disjoint trees that use no foreign terminals. -/
structure Realization (G : Network V E) (T : Finset V) (F : Finset E)
    (P : Finset (Finset V)) (A : Finset V → Finset E) : Prop where
  subset : P.biUnion A ⊆ F
  disjoint : (P : Set (Finset V)).PairwiseDisjoint A
  trees : ∀ K ∈ P, Tree G K (A K) ∧ Clean G T K (A K)

variable (G : Network V E) (T : Finset V) (k : ℕ)

theorem quota_le {P : Finset (Finset V)} (h : Feasible G T k P) : k ≤ T.card := by
  rw [← h.cover, Finset.card_biUnion h.disjoint]
  calc
    k = ∑ _K ∈ P, 1 := by simp [h.count]
    _ ≤ _ := Finset.sum_le_sum (fun K hK => Finset.card_pos.mpr (h.nonempty K hK))

omit [DecidableEq V] in
private theorem reverse {F : Finset E} {x y : V} (h : Physical.Reach G F x y) :
    Physical.Reach G F y x := by
  induction h with
  | refl => exact .refl
  | tail _ he ih =>
    exact Network.compose G (.tail .refl (G.adj_symm he)) ih

omit [DecidableEq V] in
private theorem side_tree {F : Finset E} {K : Finset V} {x : V}
    (hf : Physical.Forest G F) (hx : x ∈ K)
    (h : ∀ y ∈ K, Physical.Reach G F x y) : Tree G K (Normalize.side G F x) := by
  classical
  have paths (y : V) (hy : y ∈ K) := (Normalize.reach_side_iff G).mpr (h y hy)
  refine ⟨⟨x,hx⟩, hf.mono G (Normalize.side_subset G F x), ?_, ?_⟩
  · exact fun u hu v hv =>
      Network.compose G (reverse G (paths u hu)) (paths v hv)
  · intro e he
    exact ⟨x,hx,(Normalize.reach_side_iff G).mpr (Finset.mem_filter.mp he).2⟩

/-- A cell and the deduplicated collection of cells of a label map. -/
def block (p : V → V) (i : V) := T.filter (fun v => p i = p v)

def groups (p : V → V) := T.image (block T p)

def support (F : Finset E) (p : V → V) (K : Finset V) :=
  F.filter (fun e => p (G.ends e).1 ∈ K.image p)

/-- Executable extraction from a physical list, including duplicate IDs. -/
def labels (F : List E) := Kruskal.label (Kruskal.mergers G F)

def groupList (F : List E) := groups T (labels G F)

def treeList (F : List E) := support G F.toFinset (labels G F)

theorem labels_iff (F : List E) (x y : V) :
    labels G F x = labels G F y ↔ Physical.Reach G F.toFinset x y :=
  Kruskal.label_eq G F x y

private theorem block_eq (p : V → V) {i j : V} (h : p i = p j) :
    block T p i = block T p j := by
  simp only [block,h]

private theorem self_mem (p : V → V) (x : V) (hx : x ∈ T) : x ∈ block T p x :=
  Finset.mem_filter.mpr ⟨hx,rfl⟩

private theorem support_eq (F : Finset E) (p : V → V)
    (he : ∀ x y, p x = p y ↔ Physical.Reach G F x y) (x : V) (hx : x ∈ T) :
    support G F p (block T p x) = Normalize.side G F x := by
  classical
  ext e
  simp only [support,Normalize.side,Finset.mem_filter]
  constructor
  · rintro ⟨he',h⟩
    obtain ⟨v,hv,heq⟩ := Finset.mem_image.mp h
    exact ⟨he',(he _ _).mp ((Finset.mem_filter.mp hv).2.trans heq)⟩
  · rintro ⟨he',hr⟩
    exact ⟨he',Finset.mem_image.mpr ⟨x,self_mem T p x hx,(he _ _).mpr hr⟩⟩

/-- A physical forest is partitioned by all its terminal components,
    including isolated terminals. Terminal-free components are discarded. -/
theorem extract (F : Finset E) (p : V → V)
    (he : ∀ x y, p x = p y ↔ Physical.Reach G F x y)
    (hf : Physical.Forest G F) (hq : Physical.Quota G F T k) :
    Feasible G T k (groups T p) ∧
    Realization G T F (groups T p) (support G F p) := by
  obtain ⟨R,hr,hc⟩ := hq
  have hrep : groups T p = R.image (block T p) := by
    refine Finset.Subset.antisymm ?_ (Finset.image_mono _ hr.subset)
    intro K hK
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨i,hi,hxi⟩ := hr.covers x hx
    exact Finset.mem_image.mpr ⟨i,hi,block_eq T p ((he x i).mpr hxi).symm⟩
  have hinj : Set.InjOn (block T p) (↑R : Set V) := by
    intro i hi j hj hij
    have hmem : j ∈ block T p i := hij.symm ▸ self_mem T p j (hr.subset hj)
    exact hr.separate i hi j hj ((he i j).mp (Finset.mem_filter.mp hmem).2)
  have trees (K : Finset V) (hK : K ∈ groups T p) :
      Tree G K (support G F p K) ∧ Clean G T K (support G F p K) := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hK
    rw [support_eq G T F p he x hx]
    have hconn (y : V) (hy : y ∈ block T p x) : Physical.Reach G F x y :=
      (he x y).mp (Finset.mem_filter.mp hy).2
    refine ⟨side_tree G hf (self_mem T p x hx) hconn, ?_⟩
    intro u hu v hv huv
    have huv' := Physical.reach_mono G (Normalize.side_subset G F x) huv
    exact Finset.mem_filter.mpr ⟨hv,(he x v).mpr
      (Network.compose G (hconn u hu) huv')⟩
  refine ⟨⟨?_,fun K hK => (trees K hK).1.nonempty,?_,?_,
    fun K hK => ⟨_,(trees K hK).1.connected⟩⟩,⟨?_,?_,trees⟩⟩
  · rw [hrep,Finset.card_image_of_injOn hinj,hc]
  · refine Finset.pairwiseDisjoint_iff.mpr ?_
    intro K hK L hL hmeet
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨x,hx⟩ := hmeet
    obtain ⟨hi,hj⟩ := Finset.mem_inter.mp hx
    exact block_eq T p ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)
  · ext x
    constructor
    · intro hx
      obtain ⟨K,hK,hx'⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hK
      exact (Finset.mem_filter.mp hx').1
    · exact fun hx => Finset.mem_biUnion.mpr
        ⟨block T p x,Finset.mem_image_of_mem _ hx,self_mem T p x hx⟩
  · intro e he'
    obtain ⟨K,_,hk⟩ := Finset.mem_biUnion.mp he'
    exact (Finset.mem_filter.mp hk).1
  · refine Finset.pairwiseDisjoint_iff.mpr ?_
    intro K hK L hL hmeet
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hK
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨e,he'⟩ := hmeet
    obtain ⟨hi,hj⟩ := Finset.mem_inter.mp he'
    obtain ⟨x,hx,hex⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hi).2
    obtain ⟨y,hy,hey⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hj).2
    exact block_eq T p (((Finset.mem_filter.mp hx).2.trans hex).trans
      ((Finset.mem_filter.mp hy).2.trans hey).symm)

/-- Every representative of a terminal component belongs to a block.
    A connected block contains at most one representative of the union.
    Extra terminals on paths, shared Steiner vertices and common IDs can
    cause several blocks to coalesce. -/
theorem union_quota {P : Finset (Finset V)} (hP : Feasible G T k P)
    (A : Finset V → Finset E) (ha : ∀ K ∈ P, spans G (A K) K) :
    ∃ r ≤ k, Physical.Quota G (P.biUnion A) T r := by
  let U := P.biUnion A
  obtain ⟨R,hr⟩ := Physical.representatives_exist G U T
  have hsub : R ⊆ P.biUnion (fun K => R ∩ K) := by
    intro x hx
    have hmem := hr.subset hx
    rw [← hP.cover] at hmem
    obtain ⟨K,hK,hxK⟩ := Finset.mem_biUnion.mp hmem
    exact Finset.mem_biUnion.mpr ⟨K,hK,Finset.mem_inter.mpr ⟨hx,hxK⟩⟩
  have hone (K : Finset V) (hK : K ∈ P) : (R ∩ K).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro u hu v hv
    obtain ⟨hur,huk⟩ := Finset.mem_inter.mp hu
    obtain ⟨hvr,hvk⟩ := Finset.mem_inter.mp hv
    refine hr.separate u hur v hvr (Physical.reach_mono G ?_ (ha K hK u huk v hvk))
    exact fun e he => Finset.mem_biUnion.mpr ⟨K,hK,he⟩
  have hc : R.card ≤ k := calc
    R.card ≤ ∑ K ∈ P, (R ∩ K).card := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _K ∈ P, 1 := Finset.sum_le_sum hone
    _ = k := by simp [hP.count]
  exact ⟨R.card,hc,R,hr,rfl⟩

variable (price : E → ℝ)

/-- Any set of physical witnesses for the blocks suffices. The union is
    charged once. The selected forest is a subset of that union and
    need not reproduce the input partition. -/
theorem recover_assignment (hp : ∀ e, 0 ≤ price e)
    {P : Finset (Finset V)} (hP : Feasible G T k P) (A : Finset V → Finset E)
    (ha : ∀ K ∈ P, spans G (A K) K) :
    ∃ F ⊆ P.biUnion A, Physical.Forest G F ∧ Physical.Quota G F T k ∧
      Physical.bill price F ≤ Physical.bill price (P.biUnion A) ∧
      Physical.bill price (P.biUnion A) ≤ ∑ K ∈ P, Physical.bill price (A K) := by
  obtain ⟨F,hsub,hf,hq,hb⟩ := Physical.recover_exact_forest G (quota_le G T k hP)
    (union_quota G T k hP A ha) price (fun e _ => hp e)
  exact ⟨F,hsub,hf,hq,hb,Physical.bill_paths_le P A price hp⟩

omit [DecidableEq V] in
theorem realization_bill (hp : ∀ e, 0 ≤ price e) {P : Finset (Finset V)}
    {A : Finset V → Finset E} {F : Finset E} (hr : Realization G T F P A) :
    ∑ K ∈ P, Physical.bill price (A K) ≤ Physical.bill price F := by
  unfold Physical.bill
  rw [← Finset.sum_biUnion hr.disjoint]
  exact Finset.sum_le_sum_of_subset_of_nonneg hr.subset (fun e _ _ => hp e)

variable [Fintype E]

/-- Use columnCost only on connectible blocks. This includes singletons
    even though the LP drops its singleton columns. -/
noncomputable def cost (P : Finset (Finset V)) := ∑ K ∈ P, columnCost G price K

noncomputable def prices : Set ℝ :=
  {c | ∃ P, Feasible G T k P ∧ cost G price P = c}

omit [DecidableEq V] in
theorem cost_le {K : Finset V} {F : Finset E} (h : spans G F K) :
    columnCost G price K ≤ Physical.bill price F := by
  classical
  have hm : F ∈ supports G K := by simp [supports,h]
  have hn : (supports G K).Nonempty := ⟨_,hm⟩
  rw [columnCost, dite_eq_left hn]
  exact Finset.inf'_le _ hm

omit [DecidableEq V] in
/-- A connectible nonempty block admits a single tree attaining the
    original edge-set minimum. Detached components and cycles can be
    removed under nonnegative weights. -/
theorem cheapest_tree (hp : ∀ e, 0 ≤ price e) {K : Finset V} (hne : K.Nonempty)
    (h : ∃ F, spans G F K) :
    ∃ F, Tree G K F ∧ Physical.bill price F = columnCost G price K := by
  classical
  obtain ⟨x,hx⟩ := hne
  obtain ⟨B,hB⟩ := h
  have hn : (supports G K).Nonempty := ⟨B, by simp [supports,hB]⟩
  obtain ⟨U,hu,hmin⟩ := Finset.exists_min_image (supports G K) (Physical.bill price) hn
  have hu' : spans G U K := by simpa [supports] using hu
  have hupper : Physical.bill price U ≤ columnCost G price K := by
    rw [columnCost, dite_eq_left hn]
    exact Finset.le_inf' hn _ hmin
  obtain ⟨D, hd, hf, hr⟩ := Physical.forest_spanning G U
  have ht := side_tree G hf hx (fun y hy => (hr _ _).mpr (hu' x hx y hy))
  refine ⟨_,ht,le_antisymm ?_ (cost_le G price ht.connected)⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg ((Normalize.side_subset G D x).trans hd)
    (fun e _ _ => hp e)).trans hupper

omit [DecidableEq V] in
theorem tree_minimum (hp : ∀ e, 0 ≤ price e) {K : Finset V} (hne : K.Nonempty)
    (h : ∃ F, spans G F K) :
    IsLeast {v | ∃ F, Tree G K F ∧ Physical.bill price F = v} (columnCost G price K) := by
  refine ⟨cheapest_tree G price hp hne h, ?_⟩
  rintro _ ⟨_,hf,rfl⟩
  exact cost_le G price hf.connected

omit [DecidableEq V] in
theorem singleton_cost (hp : ∀ e, 0 ≤ price e) (x : V) :
    columnCost G price {x} = 0 := by
  have h : spans G ∅ {x} := by
    intro u hu v hv
    rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
  obtain ⟨F,_,he⟩ := cheapest_tree G price hp (Finset.singleton_nonempty _) ⟨∅,h⟩
  refine le_antisymm ?_ ?_
  · simpa [Physical.bill] using cost_le G price h
  · exact (Finset.sum_nonneg (fun e _ => hp e) : 0 ≤ Physical.bill price F).trans_eq he

/-- Simultaneous independent choices of actual shortest trees, followed
    by deduplication and deletion down to the required physical quota. -/
theorem to_forest (hp : ∀ e, 0 ≤ price e) {P : Finset (Finset V)}
    (hP : Feasible G T k P) :
    ∃ (A : Finset V → Finset E) (F : Finset E),
      (∀ K ∈ P, Tree G K (A K) ∧ Physical.bill price (A K) = columnCost G price K) ∧
      F ⊆ P.biUnion A ∧ Physical.Forest G F ∧ Physical.Quota G F T k ∧
      Physical.bill price F ≤ Physical.bill price (P.biUnion A) ∧
      Physical.bill price (P.biUnion A) ≤ cost G price P := by
  classical
  have pick (K : Finset V) (hK : K ∈ P) :=
    cheapest_tree G price hp (hP.nonempty K hK) (hP.connected K hK)
  let A (K : Finset V) := if h : K ∈ P then Classical.choose (pick K h) else ∅
  have hs (K : Finset V) (hK : K ∈ P) :
      Tree G K (A K) ∧ Physical.bill price (A K) = columnCost G price K := by
    rw [show A K = _ from dite_eq_left hK]
    exact Classical.choose_spec (pick K hK)
  obtain ⟨F,hsub,hf,hq,hb,hu⟩ := recover_assignment G T k price hp hP A
    (fun K hK => (hs K hK).1.connected)
  exact ⟨A,F,hs,hsub,hf,hq,hb,hu.trans_eq (Finset.sum_congr rfl fun K hK => (hs K hK).2)⟩

omit [DecidableEq V] in
theorem cost_le_realization {P : Finset (Finset V)} {A : Finset V → Finset E}
    {F : Finset E} (hr : Realization G T F P A) :
    cost G price P ≤ ∑ K ∈ P, Physical.bill price (A K) :=
  Finset.sum_le_sum (fun K hK => cost_le G price (hr.trees K hK).1.connected)

theorem of_forest (hp : ∀ e, 0 ≤ price e) {F : Finset E}
    (hf : Physical.Forest G F) (hq : Physical.Quota G F T k) :
    ∃ P, Feasible G T k P ∧ cost G price P ≤ Physical.bill price F := by
  let p := labels G F.toList
  have he (u v : V) : p u = p v ↔ Physical.Reach G F u v := by
    simp only [p, labels_iff,Finset.toList_toFinset]
  obtain ⟨hp',ha⟩ := extract G T k F p he hf hq
  exact ⟨_,hp',(cost_le_realization G T price ha).trans (realization_bill G T price hp ha)⟩

omit [Fintype E] in
/-- Exact feasibility equivalence, independent of prices. -/
theorem feasible_iff :
    (∃ P, Feasible G T k P) ↔ ∃ F, Physical.Forest G F ∧ Physical.Quota G F T k := by
  classical
  constructor
  · rintro ⟨P,hP⟩
    let A (K : Finset V) := if h : K ∈ P then Classical.choose (hP.connected K h) else ∅
    have ha (K : Finset V) (hK : K ∈ P) : spans G (A K) K := by
      rw [show A K = _ from dite_eq_left hK]
      exact Classical.choose_spec (hP.connected K hK)
    obtain ⟨F,_,hf,hq,_⟩ :=
      recover_assignment G T k (fun _ => 0) (fun _ => le_rfl) hP A ha
    exact ⟨F,hf,hq⟩
  · rintro ⟨F,hf,hq⟩
    have he (u v : V) : labels G F.toList u = labels G F.toList v ↔ Physical.Reach G F u v := by
      rw [labels_iff,Finset.toList_toFinset]
    exact ⟨_,(extract G T k F _ he hf hq).1⟩

/-- Every threshold has the same answer in both models. In particular
    there is no special convention for disconnected infeasible inputs. -/
theorem budget_iff (hp : ∀ e, 0 ≤ price e) (b : ℝ) :
    (∃ P, Feasible G T k P ∧ cost G price P ≤ b) ↔
      ∃ F, Physical.Forest G F ∧ Physical.Quota G F T k ∧ Physical.bill price F ≤ b := by
  constructor
  · rintro ⟨P,hP,hb⟩
    obtain ⟨_,F,_,_,hf,hq,he,hu⟩ := to_forest G T k price hp hP
    exact ⟨F,hf,hq,he.trans (hu.trans hb)⟩
  · rintro ⟨F,hf,hq,hb⟩
    obtain ⟨P,hP,he⟩ := of_forest G T k price hp hf hq
    exact ⟨P,hP,he.trans hb⟩

/-- A real number is the attained minimum of one model exactly when it
    is the attained minimum of the other. This statement is unconditional
    on the existence of a connected input or an optimal solution. -/
theorem minima_iff (hp : ∀ e, 0 ≤ price e) (b : ℝ) :
    IsLeast (prices G T k price) b ↔
      IsLeast {c | ∃ F, Physical.Forest G F ∧ Physical.Quota G F T k ∧
        Physical.bill price F = c} b := by
  constructor
  · rintro ⟨⟨P,hP,rfl⟩,hmin⟩
    have lower (F : Finset E) (hf : Physical.Forest G F) (hq : Physical.Quota G F T k) :
        cost G price P ≤ Physical.bill price F := by
      obtain ⟨Q,hQ,he⟩ := of_forest G T k price hp hf hq
      exact (hmin ⟨Q,hQ,rfl⟩).trans he
    obtain ⟨F,hf,hq,hc⟩ := (budget_iff G T k price hp _).mp ⟨P,hP,le_rfl⟩
    refine ⟨⟨F,hf,hq,le_antisymm hc (lower F hf hq)⟩,?_⟩
    rintro _ ⟨A,ha,hq',rfl⟩
    exact lower A ha hq'
  · rintro ⟨⟨F,hf,hq,rfl⟩,hmin⟩
    have lower (P : Finset (Finset V)) (hP : Feasible G T k P) :
        Physical.bill price F ≤ cost G price P := by
      obtain ⟨A,ha,hq',hc⟩ := (budget_iff G T k price hp _).mp ⟨P,hP,le_rfl⟩
      exact (hmin ⟨A,ha,hq',rfl⟩).trans hc
    obtain ⟨P,hP,he⟩ := of_forest G T k price hp hf hq
    refine ⟨⟨P,hP,le_antisymm he (lower P hP)⟩,?_⟩
    rintro _ ⟨Q,hQ,rfl⟩
    exact lower Q hQ

/-- On any feasible instance the minimum partition cost is attained,
    with exactly the bill of any optimum physical forest. -/
theorem optimum (hp : ∀ e, 0 ≤ price e) {F : Finset E}
    (ho : Physical.Optimal G T k price F) :
    IsLeast (prices G T k price) (Physical.bill price F) := by
  have hl (P : Finset (Finset V)) (hP : Feasible G T k P) :
      Physical.bill price F ≤ cost G price P := by
    obtain ⟨A,hf,hq,hb⟩ :=
      (budget_iff G T k price hp _).mp ⟨P,hP,le_rfl⟩
    exact (ho.2.2 A hf hq).trans hb
  obtain ⟨P,hP,hb⟩ := of_forest G T k price hp ho.1 ho.2.1
  refine ⟨⟨P,hP,le_antisymm hb (hl P hP)⟩,?_⟩
  rintro _ ⟨Q,hQ,rfl⟩
  exact hl Q hQ

/-- At a joint optimum one may insist that every independently priced
    tree avoids all foreign terminals. This asserts existence after free
    regrouping. A fixed prescribed block can have unavoidable extra
    terminals on its routes. -/
theorem clean_optimum (hp : ∀ e, 0 ≤ price e) {F : Finset E}
    (ho : Physical.Optimal G T k price F) :
    ∃ P A, Feasible G T k P ∧ Realization G T F P A ∧
      (∀ K ∈ P, Physical.bill price (A K) = columnCost G price K) ∧
      cost G price P = Physical.bill price F ∧
      IsLeast (prices G T k price) (cost G price P) := by
  let p := labels G F.toList
  let P := groups T p
  let A := support G F p
  have he (u v : V) : p u = p v ↔ Physical.Reach G F u v := by
    simp only [p, labels_iff,Finset.toList_toFinset]
  obtain ⟨hP,ha⟩ := extract G T k F p he ho.1 ho.2.1
  have hmin := optimum G T k price hp ho
  have h₁ : Physical.bill price F ≤ cost G price P := hmin.2 ⟨P,hP,rfl⟩
  have h₂ : cost G price P ≤ ∑ K ∈ P, Physical.bill price (A K) := cost_le_realization G T price ha
  have h₃ : (∑ K ∈ P, Physical.bill price (A K)) ≤ Physical.bill price F :=
    realization_bill G T price hp ha
  have heq := le_antisymm (h₂.trans h₃) h₁
  refine ⟨P,A,hP,ha,?_,heq,heq.symm ▸ hmin⟩
  have each (K : Finset V) (hK : K ∈ P) :
      columnCost G price K ≤ Physical.bill price (A K) :=
    cost_le G price (ha.trees K hK).1.connected
  exact fun K hK =>
    ((Finset.sum_eq_sum_iff_of_le each).mp (le_antisymm h₂ (h₃.trans h₁)) K hK).symm

/-- Direct extraction from any returned physical forest. The actual
    assigned edge sets can be used as witnesses without solving Steiner
    tree again. -/
theorem list_bound (hp : ∀ e, 0 ≤ price e) (F : List E)
    (hf : Physical.Forest G F.toFinset) (hq : Physical.Quota G F.toFinset T k) :
    let P := groupList G T F
    let A := treeList G F
    Feasible G T k P ∧ Realization G T F.toFinset P A ∧
      cost G price P ≤ ∑ K ∈ P, Physical.bill price (A K) ∧
      (∑ K ∈ P, Physical.bill price (A K)) ≤ Physical.bill price F.toFinset := by
  obtain ⟨hP,ha⟩ := extract G T k F.toFinset _ (labels_iff G F) hf hq
  exact ⟨hP,ha,cost_le_realization G T price ha,realization_bill G T price hp ha⟩

/-- The capped LP is a lower bound for every independent partition,
    including those whose individually cheapest trees overlap. -/
theorem lp_le_cost (hp : ∀ e, 0 ≤ price e) {P : Finset (Finset V)}
    (hP : Feasible G T k P) : lp G T k price ≤ cost G price P := by
  obtain ⟨F,hf,hq,hb⟩ := (budget_iff G T k price hp _).mp ⟨P,hP,le_rfl⟩
  exact (lp_le_forest G T k price hp F hf hq).trans hb

theorem K2_groups [Fintype V] (hp : ∀ e, 0 ≤ price e)
    (feas : ∃ P, Feasible G T k P) :
    ∃ P, Feasible G T k P ∧ IsLeast (prices G T k price) (cost G price P) ∧
      lp G T k price ≤ cost G price P ∧ cost G price P ≤ Real.log 4 * lp G T k price := by
  have hphys := (feasible_iff G T k).mp feas
  obtain ⟨Q,hQ⟩ := feas
  obtain ⟨F,ho,hl,hu⟩ := K2 G price hp T k (quota_le G T k hQ) hphys
  obtain ⟨P,_,hP,_,_,he,hmin⟩ := clean_optimum G T k price hp ho
  exact ⟨P,hP,hmin,hl.trans_eq he.symm,he.le.trans hu⟩

/-- The abstract grouping and its physically disjoint witnesses inherit
    K1's guarantee, and the same certificate lower-bounds every partition. -/
theorem K1_output (w : E → ℚ) (hp : ∀ e, 0 ≤ w e)
    {ε : ℝ} {F : List E} {y : Cert.Chain V} (hc : Correct G w T k ε F y) :
    let p := fun e => (w e : ℝ)
    let P := groupList G T F
    let A := treeList G F
    Feasible G T k P ∧ Realization G T F.toFinset P A ∧
      cost G p P ≤ ∑ K ∈ P, Physical.bill p (A K) ∧
      (∑ K ∈ P, Physical.bill p (A K)) ≤ Physical.bill p F.toFinset ∧
      Physical.bill p F.toFinset ≤ (Real.log 4 + ε) * (y.valueQ T k : ℝ) ∧
      ∀ Q, Feasible G T k Q → (y.valueQ T k : ℝ) ≤ cost G p Q := by
  let p := fun e => (w e : ℝ)
  have hn : ∀ e, 0 ≤ p e := fun e => Rat.cast_nonneg.mpr (hp e)
  obtain ⟨hP,hr,hl,hu⟩ := list_bound G T k p hn F hc.forest hc.quota
  exact ⟨hP,hr,hl,hu,hc.upper,fun _ h => hc.lower.trans (lp_le_cost G T k p hn h)⟩

/-- Even the sum of the costs of the extracted trees obeys the bound
    against every independently priced choice of terminal groups. -/
theorem K1_ratio (w : E → ℚ) (hp : ∀ e, 0 ≤ w e)
    {ε : ℝ} (hε : 0 ≤ ε) {F : List E} {y : Cert.Chain V} (hc : Correct G w T k ε F y)
    {Q : Finset (Finset V)} (hQ : Feasible G T k Q) :
    let p := fun e => (w e : ℝ)
    let P := groupList G T F
    cost G p P ≤ ∑ K ∈ P, Physical.bill p (treeList G F K) ∧
      (∑ K ∈ P, Physical.bill p (treeList G F K)) ≤ (Real.log 4 + ε) * cost G p Q := by
  obtain ⟨_,_,hl,hu,hb,hcert⟩ := K1_output G T k w hp hc
  have hn : 0 ≤ Real.log 4 + ε := add_nonneg (Real.log_nonneg (by norm_num)) hε
  exact ⟨hl, (hu.trans hb).trans (mul_le_mul_of_nonneg_left (hcert Q hQ) hn)⟩

/-- Specialization to the actual solver, with a precise failure branch. -/
theorem solve_groups (es : List E) (w : E → ℚ) (vs ts : List V) (a b : ℕ)
    (hp : ∀ e, 0 ≤ w e) (he : ∀ e, e ∈ es) (hv : ∀ v, v ∈ vs)
    (ha : 0 < a) (hab : a ≤ b) :
    let T' := ts.toFinset
    let p := fun e => (w e : ℝ)
    match solve G es w vs ts k a b with
    | none => ¬ ∃ P, Feasible G T' k P
    | some (F,y) =>
      Feasible G T' k (groupList G T' F) ∧
      Realization G T' F.toFinset (groupList G T' F) (treeList G F) ∧
      cost G p (groupList G T' F) ≤ Physical.bill p F.toFinset ∧
      Physical.bill p F.toFinset ≤ (Real.log 4 + (a:ℝ)/b) * (y.valueQ T' k : ℝ) ∧
      ∀ Q, Feasible G T' k Q → (y.valueQ T' k : ℝ) ≤ cost G p Q := by
  have hs := K1 G es w vs ts k a b hp he hv ha hab
  cases hz : solve G es w vs ts k a b with
  | none =>
    rw [hz] at hs
    exact mt (feasible_iff G ts.toFinset k).mp hs
  | some result =>
    rcases result with ⟨F,y⟩
    rw [hz] at hs
    change Correct G w ts.toFinset k ((a:ℝ)/b) F y at hs
    obtain ⟨hP,hr,hl,hu,hb,hq⟩ := K1_output G ts.toFinset k w hp hs
    exact ⟨hP,hr,hl.trans hu,hb,hq⟩

end KSum.Partition
