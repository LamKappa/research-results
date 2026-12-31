import KSum.Moves

/- Initial routed state for K1. The program uses rational shortest routes
   and truncated Kruskal. The comparison forest is used only in the proof. -/
namespace KSum.Kruskal

variable {V E : Type} [DecidableEq V] [DecidableEq E]

omit [DecidableEq V] in
/-- A maximal light prefix dominates any feasible light subset. The
    saturation alternative handles the rank cap even at a block of ties. -/
private theorem prefix_card (G : Network V E)
    (T : Finset V) (U A B : Finset E) (s : ℕ)
    (he : ∀ j ∈ U, (G.ends j).1 ∈ T ∧ (G.ends j).2 ∈ T)
    (ha : A ⊆ U) (hb : B ⊆ U) (fa : Physical.Forest G A)
    (fb : Physical.Forest G B) (bc : B.card ≤ s)
    (hp : A.card = s ∨ ∀ u v, Physical.Reach G U u v → Physical.Reach G A u v) :
    B.card ≤ A.card := by
  rcases hp with hc | hreach
  · exact bc.trans_eq hc.symm
  by_contra! hlt
  obtain ⟨j, hj, hn, hf⟩ := Physical.forest_augment G fa fb
    (fun i hi => he i (ha hi)) (fun i hi => he i (hb hi)) hlt
  have hr : Physical.Reach G U (G.ends j).1 (G.ends j).2 :=
    .tail .refl ⟨j, by simp [Physical.active, hb hj], Or.inl (Prod.eta _)⟩
  exact ((Physical.forest_insert_iff G hn).mp hf).2 (hreach _ _ hr)

omit [DecidableEq V] in
private theorem heavy_add_light (U D : Finset E) (c : E → ℝ) (t : ℝ) (h : D ⊆ U) :
    (D \ light U c t).card + (light D c t).card = D.card := by
  have he := Finset.card_sdiff_add_card_inter D (light U c t)
  simpa only [light, Finset.inter_filter, Finset.inter_eq_left.mpr h] using he

/-- Truncated Kruskal minimizes an additive price on the entire input
    pool. Sorting may use any linearly ordered type whose comparison
    respects that price, in particular exact rational arithmetic. -/
theorem minimum {α : Type} [LinearOrder α] (G : Network V E)
    (T : Finset V) (pool : List E) (s : ℕ) (w : E → α) (c : E → ℝ)
    (hw : ∀ i j, w j ≤ w i → c j ≤ c i)
    (hn : ∀ e ∈ pool.toFinset, 0 ≤ c e)
    (he : ∀ j ∈ pool.toFinset, (G.ends j).1 ∈ T ∧ (G.ends j).2 ∈ T)
    (C : Finset E) (hC : C ⊆ pool.toFinset) (hf : Physical.Forest G C) (hc : C.card = s) :
    let R := (scan G s [] (order w pool)).toFinset
    R ⊆ pool.toFinset ∧ Physical.Forest G R ∧ R.card = s ∧
      Physical.bill c R ≤ Physical.bill c C := by
  let R := (scan G s [] (order w pool)).toFinset
  have hempty : Physical.Forest G ([] : List E).toFinset := by simp [Physical.Forest]
  obtain ⟨hr, _, hfor, _, _⟩ := scan_spec G s [] (order w pool) hempty (by simp)
  rw [order_set] at hr
  simp only [List.toFinset_nil, Finset.union_empty] at hfor
  have hcard : R.card = s := by
    have hsat := exchange_saturates G s pool [] w T C
      (by simpa only [List.toFinset_nil, Finset.union_empty] using he)
      (by simpa only [List.toFinset_nil, Finset.union_empty] using hC) hf hc.ge
    simpa only [exchange, scan, List.toFinset_nil, Finset.union_empty] using hsat
  refine ⟨hr, hfor, hcard, ?_⟩
  unfold Physical.bill
  rw [← layer_sum pool.toFinset c _ hr, ← layer_sum pool.toFinset c C hC]
  refine Finset.sum_le_sum ?_
  intro t ht
  have ht0 : 0 ≤ t := by
    obtain ⟨e, he', rfl⟩ := Finset.mem_image.mp ht
    exact hn e he'
  refine mul_le_mul_of_nonneg_left ?_ (width_nonneg _ ht0)
  have hp := scan_threshold G s [] pool w hempty (by simp) (fun j => c j < t)
    (fun i j h h' => lt_of_le_of_lt (hw i j h) h')
  simp only [List.toFinset_nil, Finset.union_empty] at hp
  have hl : (light C c t).card ≤ (light R c t).card := by
    refine prefix_card G T (light pool.toFinset c t) _ _ s
      (fun e he' => he e (Finset.mem_filter.mp he').1) ?_ ?_
      (hfor.mono G (Finset.filter_subset _ _)) (hf.mono G (Finset.filter_subset _ _))
      ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hc) hp
    · exact Finset.filter_subset_filter _ hr
    · exact Finset.filter_subset_filter _ hC
  have hr' := heavy_add_light pool.toFinset R c t hr
  have hc' := heavy_add_light pool.toFinset C c t hC
  have hle : (R \ light pool.toFinset c t).card ≤ (C \ light pool.toFinset c t).card := by
    omega
  exact_mod_cast hle

end KSum.Kruskal

namespace KSum.Init

variable {V E : Type} [DecidableEq V] [DecidableEq E]

/-- The depth-band comparison with one level needs only tips and forks
    with two tip children. A singleton contributes a zero-price loop. -/
private def link : BTree V → V × V
  | .tip x => (x,x)
  | .fork _ l _ r _ => (l.root, r.root)

omit [DecidableEq V] in
private theorem height_zero_tip (p : BTree V) (hh : p.height = 0) :
    ∃ x, p = .tip x := by
  cases p with
  | tip x => exact ⟨x,rfl⟩
  | fork => simp [BTree.height] at hh

omit [DecidableEq V] in
private theorem route_rev (G : Network V E) (price : E → ℝ)
    {x y : V} {c : ℝ} (h : Normalize.Route G price x y c) :
    Normalize.Route G price y x c := by
  obtain ⟨A, hA, hc⟩ := h
  refine ⟨A, ?_, hc⟩
  clear hc
  induction hA with
  | refl => exact .refl
  | tail _ hstep ih =>
    exact Network.compose G (.tail .refl (G.adj_symm hstep)) ih

private theorem link_good (G : Network V E) (price : E → ℝ)
    (hp : ∀ e, 0 ≤ price e) (p : BTree V) (hh : p.height ≤ 1)
    (hr : p.Routed (Normalize.Route G price)) :
    (link p).1 ∈ p.labels ∧ (link p).2 ∈ p.labels ∧
      Normalize.Route G price (link p).1 (link p).2 p.cost ∧
      ∀ U : Finset (V × V), link p ∈ U →
        ∀ x ∈ p.labels, ∀ y ∈ p.labels, Physical.Reach (pairs V) U x y := by
  cases p with
  | tip x =>
    refine ⟨List.mem_singleton_self _, List.mem_singleton_self _, Normalize.route_zero G price x, ?_⟩
    intro U _ u hu v hv
    simp only [BTree.labels, List.mem_singleton] at hu hv
    rw [hu, hv]
  | fork v l a r b =>
    have h₀ : max l.height r.height = 0 := by simp only [BTree.height] at hh; omega
    obtain ⟨x, rfl⟩ := height_zero_tip l (by omega)
    obtain ⟨y, rfl⟩ := height_zero_tip r (by omega)
    obtain ⟨_, hx, _, hy⟩ := hr
    simp only [link, BTree.root, BTree.cost, zero_add, add_zero, BTree.labels, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨Or.inl trivial, Or.inr trivial, Normalize.route_add G price hp (route_rev G price hx) hy, ?_⟩
    intro U he i hi j hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact .refl
    · exact .tail .refl ⟨_, by simpa [Physical.active] using he, Or.inl rfl⟩
    · exact .tail .refl ⟨_, by simpa [Physical.active] using he, Or.inr rfl⟩
    · exact .refl

private theorem links_cost (w : V × V → ℝ) (hw : ∀ e, 0 ≤ w e) (ps : List (BTree V))
    (hle : ∀ p ∈ ps, w (link p) ≤ p.cost) :
    Physical.bill w (ps.map link).toFinset ≤ (ps.map BTree.cost).sum := by
  induction ps with
  | nil => simp [Physical.bill]
  | cons p ps ih =>
    have hp := hle p List.mem_cons_self
    have hps := ih (fun _ h => hle _ (List.mem_cons_of_mem p h))
    rw [List.map_cons, List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases h : link p ∈ (ps.map link).toFinset
    · rw [Finset.insert_eq_of_mem h]
      exact hps.trans (le_add_of_nonneg_left ((hw _).trans hp))
    · unfold Physical.bill
      rw [Finset.sum_insert h]
      exact add_le_add hp hps

/-- Apply the proved depth-band construction at height one. Its total
    charge is at most twice the original bill. Collapsing repeated ordered
    pairs can only lower the charge and preserves every required connection.
    Only the analysis uses this pool, never the implementation. -/
theorem comparison (G : Network V E) (price : E → ℝ)
    (hp : ∀ e, 0 ≤ price e) (T : Finset V) (k : ℕ) (hk : k ≤ T.card)
    (F : Finset E) (hf : Physical.Forest G F) (hq : Physical.Quota G F T k)
    (U : Finset (V × V)) (w : V × V → ℝ) (hi : inside U T) (hw : ∀ e, 0 ≤ w e)
    (hroute : ∀ x ∈ T, ∀ y ∈ T, ∀ c, Normalize.Route G price x y c →
      (x,y) ∈ U ∧ w (x,y) ≤ c) :
    ∃ C ⊆ U, Physical.Forest (pairs V) C ∧ C.card = T.card - k ∧
      Physical.bill w C ≤ 2 * Physical.bill price F := by
  obtain ⟨R, hR, hcount⟩ := hq
  obtain ⟨family, good, _, connected, budget⟩ :=
    Normalize.bounded_comparison_from_graph G price hp T F hf R hR 0
  let lists (r : V) := ((family r).map link).toFinset
  let A := R.biUnion lists
  have quote (r : V) (hr : r ∈ R) (p : BTree V) (hmem : p ∈ family r) :
      link p ∈ U ∧ w (link p) ≤ p.cost := by
    obtain ⟨hroute', hh, _, hl⟩ := good r hr p hmem
    obtain ⟨hx, hy, hxy, _⟩ := link_good G price hp p hh hroute'
    exact hroute _ (hl _ hx).1 _ (hl _ hy).1 _ hxy
  have hsub : A ⊆ U := by
    intro e he
    obtain ⟨r, hr, hmem⟩ := Finset.mem_biUnion.mp he
    obtain ⟨p, hmem', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hmem)
    exact (quote r hr p hmem').1
  have links (r : V) (hr : r ∈ R) (p : BTree V) (hmem : p ∈ family r) :
      ∀ x ∈ p.labels, ∀ y ∈ p.labels, Physical.Reach (pairs V) A x y := by
    obtain ⟨hroute', hh, _, _⟩ := good r hr p hmem
    exact (link_good G price hp p hh hroute').2.2.2 A
      (Finset.mem_biUnion.mpr ⟨r, hr, List.mem_toFinset.mpr (List.mem_map.mpr ⟨p,hmem,rfl⟩)⟩)
  obtain ⟨C, hc, hfc, hcc⟩ := comparison_rank_from_pieces G (pairs V) T k hk F R hR hcount
    family (fun r hr u hu hru => connected r hr u hu r (hR.subset hr) hru .refl)
    A (fun j hj => hi _ (hsub hj)) links
  refine ⟨C, hc.trans hsub, hfc, hcc, ?_⟩
  calc
    Physical.bill w C ≤ Physical.bill w A :=
      Finset.sum_le_sum_of_subset_of_nonneg hc (fun j _ _ => hw j)
    _ ≤ ∑ r ∈ R, Physical.bill w (lists r) := Physical.bill_paths_le R lists w hw
    _ ≤ ∑ r ∈ R, ((family r).map BTree.cost).sum :=
      Finset.sum_le_sum (fun r hr => links_cost w hw _ (fun p h => (quote r hr p h).2))
    _ ≤ _ := by norm_num at budget; exact budget

private theorem harmonic_le_count (n : ℕ) : H n ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [H_succ, Nat.cast_succ]
    exact add_le_add ih (div_le_self (by norm_num) (by simp))

omit [DecidableEq V] in
/-- The initial harmonic potential is bounded by the sum of individual
    path bills, including repeated charges across paths in this upper bound. -/
theorem potential_le_sum [Fintype E] (price : E → ℝ) (hp : ∀ e, 0 ≤ price e)
    (S : Finset (V × V)) (P : V × V → Finset E) :
    potential Finset.univ price (tags S P) ≤ ∑ j ∈ S, Physical.bill price (P j) := by
  calc
    _ ≤ ∑ e, price e * ((tags S P e).card : ℝ) :=
      Finset.sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (harmonic_le_count _) (hp e))
    _ = ∑ j ∈ S, ∑ e, if e ∈ P j then price e else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro e _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rfl
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rfl

/-- Unreachable pairs are excluded. Endpoints may be equal. Loop offers
    are harmless because the graphic scan always rejects them. -/
def pool (G : Network V E) (es : List E) (price : E → ℚ) (ts : List V) :
    List (V × V) :=
  (ts ×ˢ ts).filter (fun j => (Distance.shortest G es price j.1 j.2).isSome)

/-- Entries outside the candidate pool can never be chosen. -/
def quote (G : Network V E) (es : List E) (price : E → ℚ) (j : V × V) :
    Distance.Quote E :=
  (Distance.shortest G es price j.1 j.2).getD (0, [])

def weight (G : Network V E) (es : List E) (price : E → ℚ) (j : V × V) :
    ℚ :=
  (quote G es price j).1

/-- Return a duplicate-free list of abstract witnesses and the associated
    physical routes. Neither an optimum nor a distance oracle is an input. -/
def run (G : Network V E) (es : List E) (price : E → ℚ)
    (ts : List V) (k : ℕ) : List (V × V) × ((V × V) → List E) :=
  let sorted := Kruskal.order (weight G es price) (pool G es price ts)
  ((Kruskal.scan (pairs V) (ts.toFinset.card - k) [] sorted).dedup,
    fun j => (quote G es price j).2)

omit [DecidableEq E] in
theorem pool_length (G : Network V E) (es : List E) (price : E → ℚ) (ts : List V) :
    (pool G es price ts).length ≤ ts.length * ts.length :=
  (List.length_filter_le _ _).trans_eq (List.length_product ts ts)

omit [DecidableEq E] in
theorem pool_mem (G : Network V E) (es : List E) (price : E → ℚ)
    (ts : List V) (j : V × V) :
    j ∈ (pool G es price ts).toFinset ↔
      (j.1 ∈ ts.toFinset ∧ j.2 ∈ ts.toFinset) ∧
        ∃ q, Distance.shortest G es price j.1 j.2 = some q := by
  rcases j with ⟨x,y⟩
  simp only [pool, List.mem_toFinset, List.mem_filter, List.mem_product, Option.isSome_iff_exists]

omit [DecidableEq E] in
theorem run_nodup (G : Network V E) (es : List E) (price : E → ℚ)
    (ts : List V) (k : ℕ) : (run G es price ts k).1.Nodup :=
  List.nodup_dedup _

private theorem weight_nonneg (G : Network V E) (es : List E) (price : E → ℚ)
    (hp : ∀ e, 0 ≤ price e) (j : V × V) : 0 ≤ (weight G es price j : ℝ) := by
  unfold weight quote
  cases h : Distance.shortest G es price j.1 j.2 with
  | none => simp
  | some q =>
    have hbill : 0 ≤ Physical.bill (fun e => (price e : ℝ)) q.2.toFinset :=
      Finset.sum_nonneg (fun e _ => Rat.cast_nonneg.mpr (hp e))
    exact hbill.trans (Distance.shortest_sound hp h).2

private theorem weight_route (G : Network V E) (es : List E) (price : E → ℚ)
    (ts : List V) (hp : ∀ e, 0 ≤ price e) (all : ∀ e, e ∈ es)
    (x : V) (hx : x ∈ ts.toFinset) (y : V) (hy : y ∈ ts.toFinset) (c : ℝ)
    (hr : Normalize.Route G (fun e => (price e : ℝ)) x y c) :
    (x,y) ∈ (pool G es price ts).toFinset ∧ (weight G es price (x,y) : ℝ) ≤ c := by
  obtain ⟨F, hr, hcost⟩ := hr
  obtain ⟨q, hq, hle⟩ := Distance.shortest_complete hp all hr
  exact ⟨(pool_mem G es price ts _).mpr ⟨⟨hx,hy⟩,q,hq⟩,
    by simpa [weight, quote, hq] using hle.trans hcost⟩

private theorem run_routes (G : Network V E) (es : List E) (price : E → ℚ)
    (ts : List V) (hp : ∀ e, 0 ≤ price e) (j : V × V)
    (hj : j ∈ (pool G es price ts).toFinset) :
    Physical.Reach G (quote G es price j).2.toFinset j.1 j.2 ∧
      Physical.bill (fun e => (price e : ℝ)) (quote G es price j).2.toFinset ≤
        (weight G es price j : ℝ) := by
  obtain ⟨q, hq⟩ := ((pool_mem G es price ts j).mp hj).2
  simpa [weight, quote, hq] using Distance.shortest_sound hp hq

/-- The quoted seed cost is bounded against any feasible physical forest.
    This is useful separately from the potential estimate for a zero-price
    initial solution and for the iteration budget. -/
theorem run_cost (G : Network V E) (es : List E) (price : E → ℚ)
    (ts : List V) (k : ℕ) (hk : k ≤ ts.toFinset.card) (hp : ∀ e, 0 ≤ price e)
    (all : ∀ e, e ∈ es) (F : Finset E) (hf : Physical.Forest G F)
    (hq : Physical.Quota G F ts.toFinset k) :
    let S := (run G es price ts k).1.toFinset
    S ⊆ (pool G es price ts).toFinset ∧ Physical.Forest (pairs V) S ∧
      S.card = ts.toFinset.card - k ∧
      Physical.bill (fun j => (weight G es price j : ℝ)) S ≤
        2 * Physical.bill (fun e => (price e : ℝ)) F := by
  let U := (pool G es price ts).toFinset
  let w := fun j => (weight G es price j : ℝ)
  have hi : inside U ts.toFinset := fun j hj => ((pool_mem G es price ts j).mp hj).1
  have hn : ∀ j, 0 ≤ w j := weight_nonneg G es price hp
  obtain ⟨C, hc, hfor, hsize, hbudget⟩ :=
    comparison G (fun e => (price e : ℝ)) (fun e => Rat.cast_nonneg.mpr (hp e))
      ts.toFinset k hk F hf hq U w hi hn (weight_route G es price ts hp all)
  obtain ⟨hs, hf', hc', hmin⟩ := Kruskal.minimum (pairs V) ts.toFinset (pool G es price ts)
    (ts.toFinset.card - k) (weight G es price) w
    (fun _ _ h => Rat.cast_le.mpr h) (fun j _ => hn j) hi C hc hfor hsize
  simp only [run, List.toFinset_dedup]
  exact ⟨hs, hf', hc', hmin.trans hbudget⟩

/-- Initial K1 witness state. The only finiteness instance is used for
    summing the potential over all physical IDs. The program itself needs
    only the given lists and decidable equality on vertices. -/
theorem run_spec [Fintype E] (G : Network V E) (es : List E) (price : E → ℚ)
    (ts : List V) (k : ℕ) (hk : k ≤ ts.toFinset.card) (hp : ∀ e, 0 ≤ price e)
    (all : ∀ e, e ∈ es) (opt : Finset E)
    (ho : Physical.Optimal G ts.toFinset k (fun e => (price e : ℝ)) opt) :
    let z := run G es price ts k
    let S := z.1.toFinset
    let P := fun j => (z.2 j).toFinset
    Physical.Forest (pairs V) S ∧ inside S ts.toFinset ∧ S.card = ts.toFinset.card - k ∧
      routed G S P ∧ potential Finset.univ (fun e => (price e : ℝ)) (tags S P) ≤
        2 * Physical.bill (fun e => (price e : ℝ)) opt := by
  let z := run G es price ts k
  let S := z.1.toFinset
  let P := fun j => (z.2 j).toFinset
  obtain ⟨hs, hf, hc, hb⟩ := run_cost G es price ts k hk hp all opt ho.1 ho.2.1
  have hr (j : V × V) (hj : j ∈ S) := run_routes G es price ts hp j (hs hj)
  refine ⟨hf, fun j hj => ((pool_mem G es price ts j).mp (hs hj)).1, hc,
    fun j hj => (hr j hj).1, ?_⟩
  exact (potential_le_sum (fun e => (price e : ℝ)) (fun e => Rat.cast_nonneg.mpr (hp e))
    S P).trans ((Finset.sum_le_sum fun j hj => (hr j hj).2).trans hb)

/-- A standalone physical two-approximation, and a baseline for K1.
    The abstract state returned by run is retained for later search. -/
def baseline (G : Network V E) (es : List E) (price : E → ℚ)
    (ts : List V) (k : ℕ) : Option (List E) :=
  let z := run G es price ts k
  Decode.expandRecover G ts.toFinset k z.1 z.2

theorem baseline_spec [Fintype E] (G : Network V E) (es : List E) (price : E → ℚ)
    (ts : List V) (k : ℕ) (hk : k ≤ ts.toFinset.card) (hp : ∀ e, 0 ≤ price e)
    (all : ∀ e, e ∈ es) (opt : Finset E)
    (ho : Physical.Optimal G ts.toFinset k (fun e => (price e : ℝ)) opt) :
    ∃ F, baseline G es price ts k = some F ∧ F.Nodup ∧ F.toFinset ⊆ es.toFinset ∧
      Physical.Forest G F.toFinset ∧ Physical.Quota G F.toFinset ts.toFinset k ∧
      Physical.bill (fun e => (price e : ℝ)) F.toFinset ≤
        2 * Physical.bill (fun e => (price e : ℝ)) opt := by
  let z := run G es price ts k
  obtain ⟨hf, hi, hc, hr, hbound⟩ := run_spec G es price ts k hk hp all opt ho
  obtain ⟨F, he, hF⟩ := Decode.expand_complete G ts.toFinset k z.1 z.2 hk hf hi hc hr
  exact ⟨F, he, hF.nodup, fun e _ => List.mem_toFinset.mpr (all e), hF.forest, hF.quota,
    (Decode.expand_potential G he Finset.univ (fun e => (price e : ℝ))
      (Finset.subset_univ _) (fun e _ => Rat.cast_nonneg.mpr (hp e))).trans hbound⟩

/-- On complete graph-ID input the baseline fails exactly when the physical
    problem is infeasible. This includes invalid counts above the number of
    distinct terminals and disconnected inputs requiring too many components. -/
theorem baseline_none_iff [Fintype E] (G : Network V E) (es : List E)
    (price : E → ℚ) (ts : List V) (k : ℕ) (hp : ∀ e, 0 ≤ price e) (all : ∀ e, e ∈ es) :
    baseline G es price ts k = none ↔
      ¬ ∃ X, Physical.Forest G X ∧ Physical.Quota G X ts.toFinset k := by
  constructor
  · intro hn hex
    obtain ⟨opt, ho⟩ := Physical.optimal_exists G (fun e => (price e : ℝ)) hex
    obtain ⟨R, hR, hcard⟩ := ho.2.1
    have hk : k ≤ ts.toFinset.card := hcard ▸ Finset.card_le_card hR.subset
    obtain ⟨_, hout, _⟩ := baseline_spec G es price ts k hk hp all opt ho
    rw [hn] at hout
    contradiction
  · intro hn
    cases he : baseline G es price ts k with
    | none => rfl
    | some F =>
      unfold baseline Decode.expandRecover at he
      have hout := Decode.recover_sound G he
      exact (hn ⟨F.toFinset, hout.forest, hout.quota⟩).elim

end KSum.Init

/- K1 local search. All executed comparisons use rationals. Only the
   termination proof refers to the cost of an optimal physical forest. -/
namespace KSum.Loop

variable {V E : Type} [DecidableEq V] [DecidableEq E]
variable (G : Network V E) (es : List E) (price : E → ℚ)
  (vs ts : List V) (k h : ℕ)

/-- One remaining unit pays for the final profitability test.
    The energy itself bounds any possible drop. This permits early
    return whenever the threshold covers the entire current energy. -/
def iterate : ℕ → Move.State V E → Move.State V E
  | 0, z => z
  | fuel + 1, z =>
    let cost := Move.energy es price z
    let threshold := Cert.toll h z.1 (Move.shares es price z)
    if cost ≤ threshold then z else
      let next := Best.run G es price vs ts k h z
      if cost - Move.energy es price next ≤ threshold then z else iterate fuel next

/-- A polynomial number of calls to the proposal routine for fixed h.
    The explicit edge and terminal lists may contain duplicates. -/
def run : Move.State V E :=
  iterate G es price vs ts k h (h * (ts.toFinset.card - k) + 1)
    (Init.run G es price ts k)

def stopped (z : Move.State V E) : Prop :=
  Move.energy es price z - Move.energy es price (Best.run G es price vs ts k h z) ≤
    Cert.toll h z.1 (Move.shares es price z)

/-- Invariants hold at every prefix, including prefixes taken after an
    early return. -/
theorem iterate_invariant (P : Move.State V E → Prop)
    (keep : ∀ z, P z → P (Best.run G es price vs ts k h z))
    (n : ℕ) (z : Move.State V E) (hz : P z) :
    P (iterate G es price vs ts k h n z) := by
  induction n generalizing z with
  | zero => exact hz
  | succ n ih =>
    rw [iterate]
    dsimp only
    split
    · exact hz
    · split
      · exact hz
      · exact ih _ (keep z hz)

theorem iterate_valid (n : ℕ) (z : Move.State V E) (hz : Move.valid G ts.toFinset k z) :
    Move.valid G ts.toFinset k (iterate G es price vs ts k h n z) :=
  iterate_invariant G es price vs ts k h _ (Best.run_valid G es price vs ts k h) n z hz

theorem iterate_le (n : ℕ) (z : Move.State V E) :
    Move.energy es price (iterate G es price vs ts k h n z) ≤ Move.energy es price z :=
  iterate_invariant G es price vs ts k h (fun u => Move.energy es price u ≤ Move.energy es price z)
    (fun u hu => (Best.run_le G es price vs ts k h u).trans hu) n z le_rfl

/-- The initial shortest paths may be walks. Subsequent updates install
    deduplicated supports, each using at most one entry per physical ID. -/
def bounded (es : List E) (z : Move.State V E) : Prop :=
  z.1.Nodup ∧ ∀ j, (z.2 j).length ≤ es.length

omit [DecidableEq E] in
theorem initial_bounded : bounded es (Init.run G es price ts k) := by
  refine ⟨Init.run_nodup G es price ts k, ?_⟩
  intro j
  change (Init.quote G es price j).2.length ≤ es.length
  unfold Init.quote
  cases hq : Distance.shortest G es price j.1 j.2 with
  | none => simp
  | some q => exact (Distance.shortest_walk hq).2.2.1

theorem best_bounded (hE : ∀ e, e ∈ es) (z : Move.State V E) (hb : bounded es z) :
    bounded es (Best.run G es price vs ts k h z) := by
  refine ⟨Best.run_nodup G es price vs ts k h z hb.1, ?_⟩
  rcases Best.run_cases G es price vs ts k h z with he | ⟨u, _, he⟩
  · rw [he]
    exact hb.2
  · rw [← he, Move.step]
    split
    · intro j
      exact List.Nodup.length_le_of_subset ((Move.install_sizes _ _ _ _).2 j)
        (fun {e} _ => hE e)
    · exact hb.2

theorem iterate_bounded (hE : ∀ e, e ∈ es) (n : ℕ) :
    bounded es (iterate G es price vs ts k h n (Init.run G es price ts k)) :=
  iterate_invariant G es price vs ts k h _ (best_bounded G es price vs ts k h hE) n _
    (initial_bounded G es price ts k)

theorem run_bounded (hE : ∀ e, e ∈ es) : bounded es (run G es price vs ts k h) :=
  iterate_bounded G es price vs ts k h hE _

private theorem stopped_early (hp : ∀ e, 0 ≤ price e) (z : Move.State V E)
    (hz : Move.energy es price z ≤ Cert.toll h z.1 (Move.shares es price z)) :
    stopped G es price vs ts k h z :=
  (sub_le_self _ (Move.energy_nonneg es price _ hp)).trans hz

/-- The bound has a weak inequality for the initial allowance, while
    every accepted step spends strictly more than delta. Hence the final
    test succeeds even if both the optimum and delta are zero. -/
private theorem iterate_stops (hp : ∀ e, 0 ≤ price e) (opt delta : ℝ)
    (hd : 0 ≤ delta)
    (floor : ∀ z, Move.valid G ts.toFinset k z → opt ≤ (Move.energy es price z : ℝ))
    (unit : ∀ z, Move.valid G ts.toFinset k z →
      delta ≤ (Cert.toll h z.1 (Move.shares es price z) : ℝ))
    (n : ℕ) (z : Move.State V E) (hz : Move.valid G ts.toFinset k z)
    (budget : (Move.energy es price z : ℝ) ≤ opt + (n : ℝ) * delta) :
    stopped G es price vs ts k h (iterate G es price vs ts k h (n+1) z) := by
  induction n generalizing z with
  | zero =>
    rw [iterate]
    dsimp only
    split
    · exact stopped_early G es price vs ts k h hp z (by assumption)
    · split
      · assumption
      · rename_i hm
        have hdrop := (unit z hz).trans_lt (Rat.cast_lt.mpr (lt_of_not_ge hm))
        rw [Rat.cast_sub] at hdrop
        have hmin := floor _ (Best.run_valid G es price vs ts k h z hz)
        rw [Nat.cast_zero, zero_mul, add_zero] at budget
        exfalso
        linarith only [hmin, hdrop, hd, budget]
  | succ n ih =>
    rw [iterate]
    dsimp only
    split
    · exact stopped_early G es price vs ts k h hp z (by assumption)
    · split
      · assumption
      · rename_i hm
        have hdrop := (unit z hz).trans_lt (Rat.cast_lt.mpr (lt_of_not_ge hm))
        rw [Rat.cast_sub] at hdrop
        refine ih _ (Best.run_valid G es price vs ts k h z hz) ?_
        rw [Nat.cast_succ, add_mul, one_mul] at budget
        linarith only [hdrop, budget]

/-- Seed validity and its two-approximation budget follow from the
    physical input and use the same shortest routes as the program. -/
theorem initial_spec [Fintype E] (hp : ∀ e, 0 ≤ price e) (hE : ∀ e, e ∈ es)
    (hk : k ≤ ts.toFinset.card) (opt : Finset E)
    (ho : Physical.Optimal G ts.toFinset k (fun e => (price e : ℝ)) opt) :
    let z := Init.run G es price ts k
    Move.valid G ts.toFinset k z ∧ (Move.energy es price z : ℝ) ≤
      2 * Physical.bill (fun e => (price e : ℝ)) opt := by
  obtain ⟨hf, hi, hc, hr, hb⟩ := Init.run_spec G es price ts k hk hp hE opt ho
  exact ⟨⟨hf, hi, hc, hr⟩, (Move.energy_cast _ _ _ hE).le.trans hb⟩

/-- A valid state's bill and energy dominate the optimum. Since the
    stopping threshold divides the bill by h times the hard rank, every
    accepted drop is larger than OPT divided by that same product. -/
theorem run_spec_of_opt [Fintype E] (hh : 0 < h)
    (hp : ∀ e, 0 ≤ price e) (hE : ∀ e, e ∈ es)
    (hk : k ≤ ts.toFinset.card) (opt : Finset E)
    (ho : Physical.Optimal G ts.toFinset k (fun e => (price e : ℝ)) opt) :
    Move.valid G ts.toFinset k (run G es price vs ts k h) ∧
      stopped G es price vs ts k h (run G es price vs ts k h) := by
  let seed := Init.run G es price ts k
  let O := Physical.bill (fun e => (price e : ℝ)) opt
  let n := h * (ts.toFinset.card - k)
  let delta := O / (n : ℝ)
  have hO : 0 ≤ O := Finset.sum_nonneg (fun e _ => Rat.cast_nonneg.mpr (hp e))
  have hd : 0 ≤ delta := div_nonneg hO (Nat.cast_nonneg _)
  obtain ⟨hz, hb⟩ := initial_spec G es price ts k hp hE hk opt ho
  refine ⟨iterate_valid G es price vs ts k h _ _ hz, ?_⟩
  have shares (z : Move.State V E) (hv : Move.valid G ts.toFinset k z) :
      O ≤ ∑ j ∈ z.1.toFinset, (Move.shares es price z j : ℝ) :=
    Move.bill_le_shares G es price ts.toFinset k z hE hp hk hv opt ho
  have floor (z : Move.State V E) (hv : Move.valid G ts.toFinset k z) :
      O ≤ (Move.energy es price z : ℝ) :=
    (shares z hv).trans (Move.shares_le_energy es price z hE hp)
  have unit (z : Move.State V E) (hv : Move.valid G ts.toFinset k z) :
      delta ≤ (Cert.toll h z.1 (Move.shares es price z) : ℝ) := by
    rw [Cert.toll, Cert.total, Rat.cast_div, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast,
      Rat.cast_natCast, hv.2.2.1]
    dsimp only [delta, n]
    rw [Nat.cast_mul]
    exact div_le_div_of_nonneg_right (shares z hv) (by positivity)
  have allowance : O ≤ (n : ℝ) * delta := by
    by_cases hs : ts.toFinset.card - k = 0
    · have he : seed.1.toFinset = ∅ := Finset.card_eq_zero.mp (hz.2.2.1.trans hs)
      have hz0 := shares seed hz
      rw [he, Finset.sum_empty] at hz0
      exact hz0.trans (mul_nonneg (Nat.cast_nonneg _) hd)
    · have hn : 0 < n := Nat.mul_pos hh (Nat.pos_of_ne_zero hs)
      exact (mul_div_cancel₀ O (show (n : ℝ) ≠ 0 by positivity)).symm.le
  refine iterate_stops G es price vs ts k h hp O delta hd floor unit n seed hz ?_
  rw [two_mul] at hb
  exact hb.trans (add_le_add le_rfl allowance)

/-- The returned state is feasible and passes the actual rational stopping
    test. Vertex-list completeness is needed later for the quality of the
    proposals. Termination itself holds for every vertex list. -/
theorem run_spec (hh : 0 < h) (hp : ∀ e, 0 ≤ price e) (hE : ∀ e, e ∈ es)
    (_hV : ∀ v, v ∈ vs) (hk : k ≤ ts.toFinset.card)
    (feas : ∃ F, Physical.Forest G F ∧ Physical.Quota G F ts.toFinset k) :
    let z := run G es price vs ts k h
    Move.valid G ts.toFinset k z ∧
      Move.energy es price z - Move.energy es price (Best.run G es price vs ts k h z) ≤
        Cert.toll h z.1 (Move.shares es price z) := by
  let _ : Fintype E := ⟨es.toFinset, fun e => List.mem_toFinset.mpr (hE e)⟩
  obtain ⟨opt, ho⟩ := Physical.optimal_exists G (fun e => (price e : ℝ)) feas
  exact run_spec_of_opt G es price vs ts k h hh hp hE hk opt ho

/-- Active table dimensions at every prefix. The last inequality bounds
    the flattened support before deduplication in the physical decoder. -/
theorem prefix_size (hp : ∀ e, 0 ≤ price e) (hE : ∀ e, e ∈ es)
    (hk : k ≤ ts.toFinset.card)
    (feas : ∃ F, Physical.Forest G F ∧ Physical.Quota G F ts.toFinset k) (n : ℕ) :
    let z := iterate G es price vs ts k h n (Init.run G es price ts k)
    z.1.Nodup ∧ z.1.length = ts.toFinset.card - k ∧
      (∀ j, (z.2 j).length ≤ es.length) ∧
      (z.1.flatMap z.2).length ≤ (ts.toFinset.card - k) * es.length := by
  let _ : Fintype E := ⟨es.toFinset, fun e => List.mem_toFinset.mpr (hE e)⟩
  obtain ⟨opt, ho⟩ := Physical.optimal_exists G (fun e => (price e : ℝ)) feas
  obtain ⟨hz, _⟩ := initial_spec G es price ts k hp hE hk opt ho
  have hv := iterate_valid G es price vs ts k h n _ hz
  obtain ⟨hn, hp'⟩ := iterate_bounded G es price vs ts k h hE n
  intro z
  have hsize : z.1.length = ts.toFinset.card - k :=
    (List.toFinset_card_of_nodup hn).symm.trans hv.2.2.1
  refine ⟨hn, hsize, hp', ?_⟩
  rw [List.length_flatMap]
  refine le_trans (List.sum_le_length_nsmul _ es.length ?_) ?_
  · intro m hm
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hm
    exact hp' j
  · rw [List.length_map, smul_eq_mul, hsize]

theorem run_size (hp : ∀ e, 0 ≤ price e) (hE : ∀ e, e ∈ es)
    (hk : k ≤ ts.toFinset.card)
    (feas : ∃ F, Physical.Forest G F ∧ Physical.Quota G F ts.toFinset k) :
    let z := run G es price vs ts k h
    z.1.Nodup ∧ z.1.length = ts.toFinset.card - k ∧
      (∀ j, (z.2 j).length ≤ es.length) ∧
      (z.1.flatMap z.2).length ≤ (ts.toFinset.card - k) * es.length :=
  prefix_size G es price vs ts k h hp hE hk feas _

end KSum.Loop

/- Rational dual certificates reconstructed from the *actual* last state.
   We subtract the common interval [0,μ) from the sorted chain by replacing
   every weight w with (w-μ)₊. Rows at zero have coefficient zero. -/
namespace KSum.Cert
variable {V E : Type} [DecidableEq V]

def removeLen (h : ℕ) (S : List (V × V)) (w : V × V → ℚ) : ℚ :=
  toll h S w / (1 - 1 / (h:ℚ))

def normalizer (h : ℕ) : ℚ :=
  Anchor.coefficient h * (1 + 1 / (h:ℚ))

def factor (h : ℕ) : ℚ :=
  (1 - 1 / (h:ℚ)) / normalizer h

/-- A finite, rationally weighted list of partitions. Only entries at
    listed levels count. Distinct levels are sorted in increasing order. -/
structure Chain (V : Type) where
  levels : List ℚ
  row : ℚ → V → V
  mass : ℚ → ℚ

def build (h : ℕ) (S : List (V × V)) (w : V × V → ℚ) : Chain V :=
  let g := shave w (removeLen h S w)
  ⟨((S.map g).dedup).mergeSort (fun a b => decide (a ≤ b)), part S g,
    fun t => factor h * width (lens S g) t⟩

def Chain.isChain (T : Finset V) (k : ℕ) (c : Chain V) : Prop :=
  c.levels.Nodup ∧ c.levels.length ≤ T.card - k ∧
    c.levels.Pairwise (· ≤ ·) ∧ (∀ a b, a ≤ b → refines T (c.row a) (c.row b))

noncomputable def Chain.value (T : Finset V) (k : ℕ) (c : Chain V) : ℝ :=
  dualValue T k c.levels.toFinset c.row (fun t => (c.mass t : ℝ))

def Chain.feasible [DecidableEq E] [Fintype E] (G : Network V E)
    (T : Finset V) (k : ℕ) (price : E → ℝ) (c : Chain V) : Prop :=
  dual G T k price c.levels.toFinset c.row (fun t => (c.mass t : ℝ))

theorem build_levels (h : ℕ) (S : List (V × V)) (w : V × V → ℚ) :
    (build h S w).levels.toFinset = lens S (shave w (removeLen h S w)) := by
  ext t
  simp [build, lens]

theorem build_chain (h : ℕ) (T : Finset V) (k : ℕ)
    (S : List (V × V)) (w : V × V → ℚ) (hc : S.toFinset.card = T.card - k) :
    (build h S w).isChain T k := by
  have hn : (build h S w).levels.Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup _)
  refine ⟨hn, ?_, ?_, fun a b h => part_chain _ _ _ a b h⟩
  · rw [← List.toFinset_card_of_nodup hn,build_levels]
    exact Finset.card_image_le.trans_eq hc
  · let le (a b : ℚ) := decide (a ≤ b)
    have tr : ∀ a b c, le a b = true → le b c = true → le a c = true := by
      simp only [le,decide_eq_true_eq]
      exact fun _ _ _ => le_trans
    have all : ∀ a b, (le a b || le b a) = true := by
      simp only [le,Bool.or_eq_true,decide_eq_true_eq]
      exact le_total
    exact (List.pairwise_mergeSort tr all _).imp (fun h => of_decide_eq_true h)

theorem pos_delta {h : ℕ} (hh : 8 ≤ h) : (0:ℝ) < 1 - 1 / (h:ℝ) := by
  have he : (1:ℝ) < h := by exact_mod_cast (by omega : 1 < h)
  exact sub_pos.mpr (div_lt_self zero_lt_one he)

theorem bound_pos {h : ℕ} (hh : 8 ≤ h) : 0 < Anchor.bound h := by
  have h₁ : (1:ℝ) ≤ Anchor.bound h := by
    have := Anchor.bound_mono (show 1 ≤ h from by omega)
    simpa [Anchor.bound] using this
  exact zero_lt_one.trans_le h₁

theorem normalizer_cast (h : ℕ) :
    (normalizer h : ℝ) = Anchor.bound h * (1 + 1 / (h:ℝ)) := by
  simp only [normalizer,Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_div,
    Rat.cast_natCast,Anchor.coefficient_cast]

theorem factor_cast (h : ℕ) :
    (factor h : ℝ) = (1 - 1 / (h:ℝ)) / (Anchor.bound h * (1+1/(h:ℝ))) := by
  simp only [factor,Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_natCast,normalizer_cast]

theorem removeLen_cast (h : ℕ) (S : List (V × V)) (w : V × V → ℚ) :
    (removeLen h S w : ℝ) = (toll h S w : ℝ) / (1 - 1 / (h:ℝ)) := by
  simp only [removeLen,Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_natCast]

theorem removeLen_nonneg (h : ℕ) (S : List (V × V)) (w : V × V → ℚ)
    (hh : 8 ≤ h) (hw : ∀ j ∈ S.toFinset, 0 ≤ w j) :
    0 ≤ removeLen h S w := by
  have hd : (0:ℚ) < 1 - 1 / (h:ℚ) := by
    have hq : (1:ℚ) < h := by exact_mod_cast (by omega : 1 < h)
    exact sub_pos.mpr (div_lt_self zero_lt_one hq)
  have hb : 0 ≤ total S w := Finset.sum_nonneg hw
  exact div_nonneg (div_nonneg hb (by positivity)) hd.le

theorem width_valid (S : List (V × V)) (w : V × V → ℚ)
    (hw : ∀ j ∈ S.toFinset, 0 ≤ w j) :
    ∀ t ∈ lens S w, 0 ≤ ((width (lens S w) t : ℚ) : ℝ) := by
  intro t ht
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
  exact Rat.cast_nonneg.mpr (width_nonneg _ (hw j hj))

variable [DecidableEq E]
variable (G : Network V E) (es : List E) (price : E → ℚ)
    (vs ts : List V) (k h : ℕ) (z : Move.State V E)

def stopped : Prop :=
  Move.energy es price z - Move.energy es price (Best.run G es price vs ts k h z) ≤
    toll h z.1 (Move.shares es price z)

omit [DecidableEq V] in
private theorem route_cost (hp : ∀ e, 0 ≤ price e) (t : BTree V)
    (hr : t.Routed (Normalize.Route G (fun e => (price e : ℝ)))) : 0 ≤ t.cost := by
  have edge {x y : V} {a : ℝ}
      (ha : Normalize.Route G (fun e => (price e : ℝ)) x y a) : 0 ≤ a := by
    obtain ⟨F, _, hcost⟩ := ha
    exact (Finset.sum_nonneg fun e _ => Rat.cast_nonneg.mpr (hp e)).trans hcost
  induction t with
  | tip => exact le_rfl
  | fork x l a r b ihl ihr =>
    obtain ⟨hl, ha, hrt, hb⟩ := hr
    exact add_nonneg (add_nonneg (add_nonneg (ihl hl) (edge ha)) (ihr hrt)) (edge hb)

/-- The small-piece inequality (9) from the actual test on the best move. -/
theorem small_bound (hp : ∀ e, 0 ≤ price e) (he : ∀ e, e ∈ es) (hv : ∀ v, v ∈ vs)
    (hh : 8 ≤ h) (hz : Move.valid G ts.toFinset k z)
    (hs : stopped G es price vs ts k h z)
    (t : BTree V) (hr : t.Routed (Normalize.Route G (fun e => (price e : ℝ))))
    (ht : t.height ≤ h) (hin : t.labels.toFinset ⊆ ts.toFinset) :
    let w := Move.shares es price z
    let g := shave w (removeLen h z.1 w)
    charge ts.toFinset k (lens z.1 g) (part z.1 g)
      (fun t => ((width (lens z.1 g) t : ℚ) : ℝ)) t.labels.toFinset ≤
        (Anchor.bound h / (1-1/(h:ℝ))) * t.cost := by
  let w := Move.shares es price z
  have hw (j) (_ : j ∈ z.1.toFinset) : 0 ≤ w j := Move.shares_nonneg es price z j hp
  let μ := removeLen h z.1 w
  have hμ := removeLen_nonneg h z.1 w hh hw
  have hsize : t.labels.toFinset.card ≤ 2 ^ h := (List.toFinset_card_le _).trans
    (t.labels_len_le.trans (Nat.pow_le_pow_right (by decide) ht))
  obtain ⟨D,hD,_,hx⟩ := cuts_exist ts.toFinset _ k h z.1 w hin
    ⟨_,List.mem_toFinset.mpr t.rep_mem⟩ hsize hz.1 hz.2.1 hz.2.2.1 hw
  have hgain := Best.gain G es price vs ts k h z hp he hv (by omega) hz t hr ht hin D hD hx
  have hstop := Rat.cast_le (K := ℝ) |>.mpr (show _ ≤ toll h z.1 w from hs)
  rw [Rat.cast_sub] at hstop
  have hpay := hgain.trans hstop
  have hd := pos_delta hh
  have hmu : (1 - 1 / (h:ℝ)) * (μ:ℝ) = (toll h z.1 w : ℝ) := by
    rw [show (μ:ℝ) = _ from removeLen_cast h z.1 w,mul_div_cancel₀ _ hd.ne']
  refine le_trans (clipped_column ts.toFinset _ k z.1 w D hD hx μ).le ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  rcases sum_shave_bound z.1 w D hD hw μ hμ with hzero | hsave
  · rw [hzero,zero_mul]
    exact mul_nonneg (Anchor.bound_nonneg h) (route_cost G price hp t hr)
  · have hh' := mul_le_mul_of_nonneg_left hsave hd.le
    rw [mul_add,hmu] at hh'
    unfold w at *
    linarith only [hh',hpay]

theorem factor_pos (hh : 8 ≤ h) : 0 < (factor h : ℝ) := by
  rw [factor_cast]
  exact div_pos (pos_delta hh) (mul_pos (bound_pos hh) (by positivity))

theorem feasible [Fintype E] (hp : ∀ e, 0 ≤ price e) (he : ∀ e, e ∈ es)
    (hv : ∀ v, v ∈ vs) (hh : 8 ≤ h) (hz : Move.valid G ts.toFinset k z)
    (hs : stopped G es price vs ts k h z) :
    (build h z.1 (Move.shares es price z)).feasible G ts.toFinset k (fun e => (price e : ℝ)) := by
  let w := Move.shares es price z
  let g := shave w (removeLen h z.1 w)
  let U := lens z.1 g
  let y := fun u => ((width U u : ℚ) : ℝ)
  have hy : ∀ t ∈ U, 0 ≤ y t := width_valid z.1 g (fun _ _ => le_max_right _ _)
  have hsml := small_bound G es price vs ts k h z hp he hv hh hz hs
  have extd := extend_columns G (fun e => (price e : ℝ))
    (fun e => Rat.cast_nonneg.mpr (hp e)) ts.toFinset k h (by omega)
    U (part z.1 g) y hy _ (div_nonneg (Anchor.bound_nonneg h) (pos_delta hh).le) hsml
  unfold Chain.feasible dual
  rw [build_levels]
  constructor
  · intro t ht
    change 0 ≤ ((factor h * width U t : ℚ) : ℝ)
    rw [Rat.cast_mul]
    exact mul_nonneg (factor_pos _ hh).le (hy _ ht)
  · intro K hK
    have heq : (factor h : ℝ) * (Anchor.bound h / (1-1/(h:ℝ)) *
        (1+1/(h:ℝ))) = 1 := by
      have hh₁ := pos_delta hh
      have hh₂ := bound_pos hh
      have hh₃ : 0 < (1:ℝ) + 1/(h:ℝ) := by positivity
      rw [factor_cast]
      have hh₄ : 1 < (h:ℝ) := by exact_mod_cast (show 1 < h by omega)
      field_simp
    let val := columnCost G (fun e => (price e : ℝ)) K
    calc
      _ = (factor h : ℝ) * charge ts.toFinset k U (part z.1 g) y K := by
        rw [charge,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        change ((factor h * width U i : ℚ) : ℝ) * _ = _
        rw [Rat.cast_mul,mul_assoc]
        rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (extd K hK) (factor_pos h hh).le
      _ = val := by rw [← mul_assoc,heq,one_mul]

theorem value_formula (T : Finset V) (S : List (V × V)) (w : V × V → ℚ)
    (hf : Physical.Forest (pairs V) S.toFinset)
    (hi : inside S.toFinset T) (hc : S.toFinset.card = T.card - k) :
    (build h S w).value T k =
      (factor h:ℝ) * (total S (shave w (removeLen h S w)) : ℝ) := by
  let g := shave w (removeLen h S w)
  have heq (t : ℚ) : (heavy S.toFinset g t).card = demand T k (part S g t) := by
    have hl : light S.toFinset g t ⊆ S.toFinset := Finset.filter_subset _ _
    have hpart := parts_card T _ _ (hf.mono _ hl) (fun e he => hi e (hl he)) (part_induces S g t)
    have eq : heavy S.toFinset g t = S.toFinset \ light S.toFinset g t := by
      ext j
      by_cases hj : j ∈ S.toFinset <;> simp [hj, heavy, light]
    rw [eq,Finset.card_sdiff_of_subset hl]
    unfold demand
    omega
  have hv := sliceSum S g (Finset.Subset.refl S.toFinset)
  change _ = total S g at hv
  unfold Chain.value dualValue
  rw [build_levels]
  change _ = (factor h:ℝ) * (total S g:ℝ)
  rw [← hv,Rat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [heq]
  change ((factor h * width (lens S g) i : ℚ) : ℝ) * (demand T k (part S g i):ℝ) = _
  rw [Rat.cast_mul,Rat.cast_mul,Rat.cast_natCast,mul_assoc]

theorem total_nonneg (S : List (V × V)) (w : V × V → ℚ)
    (hw : ∀ j ∈ S.toFinset, 0 ≤ w j) : (0:ℝ) ≤ (total S w:ℝ) :=
  Rat.cast_nonneg.mpr (Finset.sum_nonneg hw)

theorem mass_bound (S : List (V × V)) (w : V × V → ℚ)
    (hw : ∀ j ∈ S.toFinset, 0 ≤ w j) (hh : 8 ≤ h) :
    (1-2/(h:ℝ)) * (total S w:ℝ) ≤
      (1-1/(h:ℝ)) * (total S (shave w (removeLen h S w)):ℝ) := by
  let μ := removeLen h S w
  have hd := pos_delta hh
  have hmul := mul_le_mul_of_nonneg_left (sum_shave_lower S w μ) hd.le
  have ht : (1-1/(h:ℝ)) * (μ:ℝ) = (toll h S w : ℝ) := by
    rw [show (μ:ℝ) = _ from removeLen_cast h S w, mul_div_cancel₀ _ hd.ne']
  have hloss : (S.toFinset.card:ℝ) * (toll h S w : ℝ) ≤ (total S w : ℝ) / h := by
    by_cases hn : S.toFinset.card = 0
    · rw [hn,Nat.cast_zero,zero_mul]
      exact div_nonneg (total_nonneg _ _ hw) (Nat.cast_nonneg h)
    · have hn' : (0:ℝ) < S.toFinset.card := by exact_mod_cast Nat.pos_of_ne_zero hn
      rw [toll,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_natCast]
      apply le_of_eq
      field_simp
  refine le_trans ?_ hmul
  rw [mul_sub, mul_left_comm _ (S.toFinset.card:ℝ), ht]
  refine le_trans ?_ (sub_le_sub_left hloss _)
  exact le_of_eq (by ring)

theorem ratio_bound {ε : ℝ} (he : ε ≤ 1) (hh : 8 ≤ h) (heh : 8 ≤ ε * h) :
    (normalizer h:ℝ) ≤ (Real.log 4 + ε) * (1 - 2/(h:ℝ)) := by
  rw [normalizer_cast]
  refine le_trans (mul_le_mul_of_nonneg_right (Anchor.bound_le_log h)
    (show (0 : ℝ) ≤ 1 + 1/(h:ℝ) by positivity)) ?_
  have hv : 0 < (h:ℝ) := by exact_mod_cast (by omega : 0 < h)
  field_simp
  linarith only [he,heh,log_four_bounds.2]

theorem certificate_cost (T : Finset V) (S : List (V × V)) (w : V × V → ℚ)
    (hf : Physical.Forest (pairs V) S.toFinset)
    (hi : inside S.toFinset T) (hc : S.toFinset.card = T.card - k)
    (hw : ∀ j ∈ S.toFinset, 0 ≤ w j)
    {ε : ℝ} (he : ε ≤ 1) (hh : 8 ≤ h) (heh : 8 ≤ ε * h) :
    (total S w:ℝ) ≤ (Real.log 4 + ε) * (build h S w).value T k := by
  rw [value_formula k h T S w hf hi hc]
  let g := shave w (removeLen h S w)
  have hnorm : 0 < (normalizer h : ℝ) := by
    rw [normalizer_cast]
    exact mul_pos (bound_pos hh) (by positivity)
  have halg : (normalizer h : ℝ) * (factor h : ℝ) = 1 - 1 / (h:ℝ) := by
    rw [factor,Rat.cast_div,mul_div_cancel₀ _ hnorm.ne']
    push_cast
    rfl
  have hpos : 0 < 1 - 2 / (h:ℝ) := by
    have lt : (2:ℝ) < h := by exact_mod_cast (by omega : 2 < h)
    exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ) < h)).mpr lt)
  apply le_of_mul_le_mul_left _ hpos
  calc
    _ ≤ (1-1/(h:ℝ)) * (total S g : ℝ) := mass_bound h S w hw hh
    _ = (normalizer h : ℝ) * ((factor h:ℝ) * (total S g : ℝ)) := by
          rw [← mul_assoc,halg]
    _ ≤ _ := mul_le_mul_of_nonneg_right (ratio_bound h he hh heh)
      (mul_nonneg (factor_pos h hh).le (total_nonneg S g (fun _ _ => le_max_right _ _)))
    _ = _ := by rw [mul_assoc, mul_left_comm]

end KSum.Cert

/- Explicit graph inputs and rational accuracy. Functional correctness of
the algorithm. Running time is tracked separately. -/
namespace KSum

def horizon (a b : ℕ) : ℕ := (8*b-1)/a + 1

theorem horizon_bounds {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    8 ≤ horizon a b ∧ 8 ≤ ((a:ℝ)/b) * (horizon a b:ℝ) ∧
      (horizon a b:ℝ) < 8 / ((a:ℝ)/b) + 1 := by
  have hb : 0 < b := ha.trans_le hab
  have lower : 8*b ≤ horizon a b * a := by
    have he : 8*b-1 < horizon a b * a :=
      (Nat.div_lt_iff_lt_mul ha).mp (Nat.lt_succ_self ((8*b-1)/a))
    omega
  have upper : (horizon a b-1) * a < 8*b := by
    unfold horizon
    rw [Nat.add_sub_cancel]
    exact (Nat.div_mul_le_self _ _).trans_lt (by omega)
  have l8 : 8 ≤ horizon a b := by
    apply le_of_mul_le_mul_right _ ha
    exact (Nat.mul_le_mul_left _ hab).trans lower
  have hab' : (0:ℝ) < a := by exact_mod_cast ha
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  refine ⟨l8, ?_, ?_⟩
  · rw [div_mul_eq_mul_div,le_div_iff₀ hb',mul_comm (a:ℝ)]
    exact_mod_cast lower
  · have he := Nat.cast_lt (α := ℝ) |>.mpr upper
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ horizon a b),Nat.cast_one,
      Nat.cast_mul,Nat.cast_ofNat] at he
    field_simp
    linarith

variable {V E : Type} [DecidableEq V] [DecidableEq E]

/-- Infeasible inputs never start the search. -/
def solve (G : Network V E) (es : List E) (price : E → ℚ)
    (vs ts : List V) (k a b : ℕ) : Option (List E × Cert.Chain V) :=
  if (Decode.recover G ts.toFinset k es).isSome then
    let h := horizon a b
    let z := Loop.run G es price vs ts k h
    (Decode.expandRecover G ts.toFinset k z.1 z.2).map fun F =>
      (F, Cert.build h z.1 (Move.shares es price z))
  else none

def Cert.Chain.records (c : Cert.Chain V) (ts : List V) : List (ℚ × List V) :=
  c.levels.map fun t => (c.mass t, ts.map (c.row t))

omit [DecidableEq V] in
theorem Cert.Chain.records_spec {c : Cert.Chain V} {T : Finset V} {k : ℕ}
    (hc : c.isChain T k) (ts : List V) :
    (c.records ts).length ≤ T.card-k ∧
      ∀ m p, (m,p) ∈ c.records ts ↔
        ∃ t ∈ c.levels, m = c.mass t ∧ p = ts.map (c.row t) := by
  refine ⟨by simpa only [Cert.Chain.records,List.length_map] using hc.2.1,?_⟩
  intro m p
  simp only [Cert.Chain.records, List.mem_map, Prod.mk.injEq]
  exact exists_congr fun _ => and_congr_right fun _ => and_congr eq_comm eq_comm

def Cert.Chain.valueQ (c : Cert.Chain V) (T : Finset V) (k : ℕ) : ℚ :=
  ∑ t ∈ c.levels.toFinset, c.mass t * (demand T k (c.row t) : ℚ)

theorem Cert.Chain.valueQ_cast (c : Cert.Chain V) (T : Finset V) (k : ℕ) :
    (c.valueQ T k : ℝ) = c.value T k := by
  simp only [Cert.Chain.valueQ,Cert.Chain.value,dualValue,Rat.cast_sum,Rat.cast_mul,
    Rat.cast_natCast]

variable [Fintype E]
variable (G : Network V E) (es : List E) (price : E → ℚ)
    (vs ts : List V) (k a b : ℕ)

structure Correct (T : Finset V) (k : ℕ) (ε : ℝ) (F : List E) (y : Cert.Chain V) : Prop where
  nodup : F.Nodup
  forest : Physical.Forest G F.toFinset
  quota : Physical.Quota G F.toFinset T k
  minimal : ∀ X ⊆ F.toFinset, ∀ r ≤ k, Physical.Quota G X T r → X = F.toFinset
  chain : y.isChain T k
  feasible : y.feasible G T k (fun e => (price e : ℝ))
  lower : (y.valueQ T k : ℝ) ≤ lp G T k (fun e => (price e : ℝ))
  benchmark : ∀ opt, Physical.Optimal G T k (fun e => (price e : ℝ)) opt →
      lp G T k (fun e => (price e : ℝ)) ≤ Physical.bill (fun e => (price e : ℝ)) opt ∧
      Physical.bill (fun e => (price e : ℝ)) opt ≤ Physical.bill (fun e => (price e : ℝ)) F.toFinset
  upper : Physical.bill (fun e => (price e : ℝ)) F.toFinset ≤
    (Real.log 4 + ε) * (y.valueQ T k : ℝ)

theorem solver_output (hp : ∀ e, 0 ≤ price e) (he : ∀ e, e ∈ es)
    (hv : ∀ v, v ∈ vs) (ha : 0 < a) (hab : a ≤ b)
    (feas : ∃ F, Physical.Forest G F ∧ Physical.Quota G F ts.toFinset k) :
    ∃ F y, solve G es price vs ts k a b = some (F,y) ∧
      Correct G price ts.toFinset k ((a:ℝ) / b) F y := by
  let T := ts.toFinset
  let h := horizon a b
  let p (e) := (price e : ℝ)
  let z := Loop.run G es price vs ts k h
  let w := Move.shares es price z
  have hw (j) (_ : j ∈ z.1.toFinset) : 0 ≤ w j := Move.shares_nonneg es price z j hp
  have hp' (e) : 0 ≤ p e := Rat.cast_nonneg.mpr (hp e)
  have hk : k ≤ T.card := by
    obtain ⟨_,_,⟨R,hR,hc⟩⟩ := feas
    exact hc ▸ Finset.card_le_card hR.subset
  have hinit : (Decode.recover G T k es).isSome := by
    obtain ⟨X,_,hx⟩ := feas
    have hne : Decode.recover G T k es ≠ none := fun hn =>
      (Decode.recover_none_iff G T k es).mp hn ⟨X,fun e _ => List.mem_toFinset.mpr (he e),hx⟩
    exact Option.isSome_iff_ne_none.mpr hne
  obtain ⟨hh,ha',_⟩ := horizon_bounds ha hab
  have heps : (a:ℝ) / b ≤ 1 := (div_le_one (by exact_mod_cast (ha.trans_le hab))).mpr
    (by exact_mod_cast hab)
  obtain ⟨hz,hs⟩ := Loop.run_spec G es price vs ts k h (by unfold h; omega) hp he hv hk feas
  obtain ⟨F,hF,out⟩ := Decode.expand_complete G T k z.1 z.2 hk hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
  let y := Cert.build h z.1 w
  have hy : y.feasible G T k p := Cert.feasible G es price vs ts k h z hp he hv hh hz hs
  refine ⟨F,y,?_,out.nodup,out.forest,out.quota,out.minimal,
    Cert.build_chain _ _ _ _ _ hz.2.2.1,hy,?_,?_,?_⟩
  · unfold solve
    rw [ite_eq_left hinit]
    exact congrArg (Option.map (fun U => (U,y))) hF
  · rw [Cert.Chain.valueQ_cast]
    exact dual_le_lp G T k p _ _ _ hp' feas hy
  · intro opt ho
    exact ⟨lp_le_forest G T k p hp' _ ho.1 ho.2.1,ho.2.2 _ out.forest out.quota⟩
  · rw [Cert.Chain.valueQ_cast]
    have hbill := Decode.expand_share G hF Finset.univ p (Finset.subset_univ _) (fun e _ => hp' e)
    have heq : (Cert.total z.1 w : ℝ) = ∑ j ∈ z.1.toFinset, share Finset.univ p
        (tags z.1.toFinset (fun i => (z.2 i).toFinset)) j := by
      rw [Cert.total, Rat.cast_sum]
      exact Finset.sum_congr rfl fun j _ => Move.shares_cast es price z j he
    exact (hbill.trans_eq heq.symm).trans
      (Cert.certificate_cost k h T z.1 w hz.1 hz.2.1 hz.2.2.1 hw heps hh ha')

/-- K1's exact feasibility, forest cost and certificate guarantee on the
    output of the deterministic rational program, with no supplied witness. -/
theorem K1 (hp : ∀ e, 0 ≤ price e) (he : ∀ e, e ∈ es) (hv : ∀ v, v ∈ vs)
    (ha : 0 < a) (hab : a ≤ b) :
    match solve G es price vs ts k a b with
    | none => ¬ ∃ F, Physical.Forest G F ∧ Physical.Quota G F ts.toFinset k
    | some (F,y) => Correct G price ts.toFinset k ((a:ℝ)/b) F y := by
  by_cases h : ∃ F, Physical.Forest G F ∧ Physical.Quota G F ts.toFinset k
  · obtain ⟨F,y,hout,hc⟩ := solver_output G es price vs ts k a b hp he hv ha hab h
    rw [hout]
    exact hc
  · have hnone : Decode.recover G ts.toFinset k es = none := by
      cases hh : Decode.recover G ts.toFinset k es with
      | none => rfl
      | some F =>
        have good := Decode.recover_sound G hh
        exact (h ⟨F.toFinset,good.forest,good.quota⟩).elim
    simp only [solve,hnone, Option.isSome_none,Bool.false_eq_true,ite_false]
    exact h

theorem K1_reject_iff (hp : ∀ e, 0 ≤ price e) (he : ∀ e, e ∈ es)
    (hv : ∀ v, v ∈ vs) (ha : 0 < a) (hab : a ≤ b) :
    solve G es price vs ts k a b = none ↔
      ¬ ∃ F, Physical.Forest G F ∧ Physical.Quota G F ts.toFinset k := by
  have h := K1 G es price vs ts k a b hp he hv ha hab
  cases ho : solve G es price vs ts k a b with
  | none =>
    rw [ho] at h
    exact ⟨fun _ => h, fun _ => rfl⟩
  | some r =>
    obtain ⟨F,y⟩ := r
    rw [ho] at h
    change Correct G price ts.toFinset k ((a:ℝ)/b) F y at h
    exact ⟨by simp,fun hno => (hno ⟨_,h.forest,h.quota⟩).elim⟩

end KSum
