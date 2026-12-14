import KSum.Trees
import KSum.Exchange

namespace KSum

variable {V E : Type} [DecidableEq V] [DecidableEq E]

/-- Covering T with k sets gives a feasible inequality for every label map.
    The sets may overlap. Truncating individual terms at the demand cannot
    invalidate the bound, and singleton sets have zero contribution. -/
private theorem cover_row (T R : Finset V) (k : ℕ) (K : V → Finset V)
    (hcard : R.card = k) (hcov : ∀ t ∈ T, ∃ i ∈ R, t ∈ K i) (p : V → V) :
    demand T k p ≤ ∑ i ∈ R.filter (fun i => 2 ≤ (K i).card), contribution T k p (K i) := by
  have hsub : T.image p ⊆ R.biUnion (fun i => (K i).image p) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i, hi, hti⟩ := hcov t ht
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_image.mpr ⟨t, hti, rfl⟩⟩
  have hraw : demand T k p ≤ ∑ i ∈ R, (parts (K i) p - 1) := by
    apply Nat.sub_le_iff_le_add.mpr
    calc
      parts T p ≤ ∑ i ∈ R, parts (K i) p :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ i ∈ R, (parts (K i) p - 1 + 1) :=
        Finset.sum_le_sum fun i _ => by omega
      _ = _ := by simp [Finset.sum_add_distrib, hcard]
  have hcap : demand T k p ≤ ∑ i ∈ R, contribution T k p (K i) := by
    by_cases h : ∀ i ∈ R, parts (K i) p - 1 ≤ demand T k p
    · apply hraw.trans
      exact Finset.sum_le_sum fun i hi => le_min (h i hi) le_rfl
    · push Not at h
      obtain ⟨i, hi, hgt⟩ := h
      calc
        demand T k p = contribution T k p (K i) := (min_eq_left hgt.le).symm
        _ ≤ _ := Finset.single_le_sum (f := fun j => contribution T k p (K j))
          (fun _ _ => Nat.zero_le _) hi
  refine hcap.trans_eq (Finset.sum_subset (Finset.filter_subset _ R) ?_).symm
  intro i hi hnot
  have ht : ¬ 2 ≤ (K i).card := fun h => hnot (Finset.mem_filter.mpr ⟨hi, h⟩)
  have hs : parts (K i) p ≤ (K i).card := Finset.card_image_le
  unfold contribution
  omega

/-- A feasible physical forest supplies an integral cover by its components
    containing at least two terminals. The construction also works in the
    presence of cycles, since it uses only reachability and disjoint supports. -/
theorem cover_from_forest (G : Network V E) (price : E → ℝ)
    (hp : ∀ e, 0 ≤ price e) (T : Finset V) (k : ℕ) (F : Finset E)
    (_hF : Physical.Forest G F) (hq : Physical.Quota G F T k) :
    ∃ (I : Finset V) (K : V → Finset V) (paths : V → Finset E),
      (∀ i ∈ I, K i ⊆ T ∧ 2 ≤ (K i).card ∧ spans G (paths i) (K i)) ∧
      (∀ p : V → V, demand T k p ≤ ∑ i ∈ I, contribution T k p (K i)) ∧
      (∑ i ∈ I, Physical.bill price (paths i)) ≤ Physical.bill price F := by
  classical
  obtain ⟨R, hR, hcard⟩ := hq
  let K (i : V) := T.filter (Physical.Reach G F i)
  let I := R.filter (fun i => 2 ≤ (K i).card)
  have rev {A : Finset E} {x y : V} (h : Physical.Reach G A x y) :
      Physical.Reach G A y x := by
    induction h with
    | refl => exact .refl
    | tail _ hs ih =>
      exact Network.compose G (.tail .refl (G.adj_symm hs)) ih
  refine ⟨I, K, Normalize.side G F, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨Finset.filter_subset _ T, (Finset.mem_filter.mp hi).2, ?_⟩
    intro u hu v hv
    have within (x : V) (hx : x ∈ K i) : Physical.Reach G (Normalize.side G F i) i x :=
      (Normalize.reach_side_iff G).mpr (Finset.mem_filter.mp hx).2
    exact Network.compose G (rev (within u hu)) (within v hv)
  · apply cover_row T R k K hcard
    intro t ht
    obtain ⟨i, hi, hti⟩ := hR.covers t ht
    exact ⟨i, hi, Finset.mem_filter.mpr ⟨ht, rev hti⟩⟩
  · have hd : (I : Set V).PairwiseDisjoint (Normalize.side G F) := by
      intro i hi j hj hne
      apply Finset.disjoint_left.mpr
      intro e hei hej
      have he₁ : Physical.Reach G F i (G.ends e).1 := (Finset.mem_filter.mp hei).2
      have he₂ : Physical.Reach G F j (G.ends e).1 := (Finset.mem_filter.mp hej).2
      exact hne (hR.separate i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
        (Network.compose G he₁ (rev he₂)))
    have hsub : I.biUnion (Normalize.side G F) ⊆ F := by
      intro e he
      obtain ⟨i, _, hei⟩ := Finset.mem_biUnion.mp he
      exact Normalize.side_subset G F i hei
    unfold Physical.bill
    rw [← Finset.sum_biUnion hd]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun e _ _ => hp e)

end KSum

/- The capped partition LP of K1/K2. A row is presented by a labeling of
   the vertices. Only equality of labels on T matters. Column prices are
   minima over the original edge IDs, not over paths without other terminals. -/
namespace KSum

variable {V E : Type} [DecidableEq V] [DecidableEq E]
variable (G : Network V E) (T : Finset V) (k : ℕ)

noncomputable def columns : Finset (Finset V) := by
  classical
  exact T.powerset.filter fun K => 2 ≤ K.card ∧ ∃ F, spans G F K

omit [DecidableEq V] in
theorem mem_columns {K : Finset V} :
    K ∈ columns G T ↔ K ⊆ T ∧ 2 ≤ K.card ∧ ∃ F, spans G F K := by
  classical
  simp only [columns, Finset.mem_filter, Finset.mem_powerset]

/-- Every equivalence relation on T can be used as an LP row.
    The choice of names outside T does not restrict the partitions. -/
theorem partition_labels (r : T → T → Prop) (hr : Equivalence r) :
    ∃ p : V → V, ∀ u v : T, p u = p v ↔ r u v := by
  classical
  let R : Setoid T := ⟨r, hr⟩
  let rep (u : T) := (Quotient.mk R u).out
  have hre (u : T) : r (rep u) u := Quotient.exact (Quotient.out_eq (Quotient.mk R u))
  let f (u : V) := if hu : u ∈ T then (rep ⟨u,hu⟩ : T).val else u
  have he (u : T) : f u = (rep u).val := by simp [f]
  refine ⟨f, fun u v => ?_⟩
  rw [he, he]
  constructor
  · intro e
    have hv := hre v
    rw [← show rep u = rep v from Subtype.ext e] at hv
    exact hr.trans (hr.symm (hre u)) hv
  · intro h
    have e : Quotient.mk R u = Quotient.mk R v := Quotient.sound h
    unfold rep
    rw [e]

variable [Fintype E] (price : E → ℝ)

noncomputable def supports (K : Finset V) : Finset (Finset E) := by
  classical
  exact Finset.univ.filter fun F => spans G F K

noncomputable def columnCost (K : Finset V) : ℝ := by
  classical
  exact if h : (supports G K).Nonempty then
    (supports G K).inf' h (Physical.bill price) else 0

omit [DecidableEq V] in
theorem columnCost_spec {K : Finset V} (hc : K ∈ columns G T) :
    ∃ F : Finset E, spans G F K ∧ Physical.bill price F = columnCost G price K ∧
      ∀ H : Finset E, spans G H K → columnCost G price K ≤ Physical.bill price H := by
  classical
  have iff (F : Finset E) : F ∈ supports G K ↔ spans G F K := by simp [supports]
  obtain ⟨U,hu⟩ := ((mem_columns G T).mp hc).2.2
  have hn : (supports G K).Nonempty := ⟨U,(iff U).mpr hu⟩
  obtain ⟨F,hF,he⟩ := Finset.exists_min_image (supports G K) (Physical.bill price) hn
  have heq : Physical.bill price F = columnCost G price K := by
    rw [columnCost, dite_eq_left hn]
    exact le_antisymm (Finset.le_inf' hn _ he) (Finset.inf'_le _ hF)
  exact ⟨F,(iff _).mp hF,heq,fun H hH => heq ▸ he H ((iff _).mpr hH)⟩

omit [Fintype E] in
def primal (x : Finset V → ℝ) : Prop :=
    (∀ K ∈ columns G T, 0 ≤ x K) ∧
    ∀ p : V → V, (demand T k p : ℝ) ≤
      ∑ K ∈ columns G T, x K * (contribution T k p K : ℝ)

noncomputable def objective (x : Finset V → ℝ) : ℝ :=
  ∑ K ∈ columns G T, x K * columnCost G price K

noncomputable def values : Set ℝ :=
  {v | ∃ x, primal G T k x ∧ objective G T price x = v}

noncomputable def lp : ℝ := sInf (values G T k price)

variable {I : Type} (levels : Finset I) (row : I → V → V) (y : I → ℝ)

/-- A sparse dual vector. Equal partitions can be represented by several
    entries: the sums add those entries with their full multiplicities. -/
def dual : Prop :=
    (∀ t ∈ levels, 0 ≤ y t) ∧
    ∀ K ∈ columns G T, (∑ t ∈ levels, y t * (contribution T k (row t) K : ℝ))
       ≤ columnCost G price K

noncomputable def dualValue : ℝ :=
    ∑ t ∈ levels, y t * (demand T k (row t) : ℝ)

theorem weak_duality {x : Finset V → ℝ} (hx : primal G T k x)
    (hy : dual G T k price levels row y) :
    dualValue T k levels row y ≤ objective G T price x := by
  calc
    _ ≤ ∑ t ∈ levels, y t * ∑ K ∈ columns G T, x K *
        (contribution T k (row t) K : ℝ) :=
      Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hx.2 (row t)) (hy.1 t ht)
    _ = ∑ K ∈ columns G T, x K *
        ∑ t ∈ levels, y t * (contribution T k (row t) K : ℝ) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun K _ =>
        Finset.sum_congr rfl fun t _ => mul_left_comm _ _ _
    _ ≤ _ := Finset.sum_le_sum fun K hK =>
      mul_le_mul_of_nonneg_left (hy.2 K hK) (hx.1 K hK)

theorem primal_of_forest (hp : ∀ e, 0 ≤ price e) (F : Finset E)
    (hf : Physical.Forest G F) (hq : Physical.Quota G F T k) :
    ∃ x : Finset V → ℝ, primal G T k x ∧
      (∀ K, ∃ n : ℕ, x K = (n : ℝ)) ∧ objective G T price x ≤ Physical.bill price F := by
  classical
  obtain ⟨R,K,P,hc,hr,hcost⟩ := cover_from_forest G price hp T k F hf hq
  have hmem (i : V) (hi : i ∈ R) : K i ∈ columns G T :=
    (mem_columns G T).mpr ⟨(hc i hi).1, (hc i hi).2.1, P i, (hc i hi).2.2⟩
  let x (B : Finset V) := ((R.filter (fun i => K i = B)).card : ℝ)
  have collapse (f : Finset V → ℝ) :
      (∑ B ∈ columns G T, x B * f B) = ∑ i ∈ R, f (K i) := by
    calc
      _ = ∑ B ∈ columns G T, ∑ i ∈ R, if K i = B then f B else 0 := by
          apply Finset.sum_congr rfl
          intro B _
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i hi => by simp [hmem i hi]
  refine ⟨x, ⟨fun B _ => Nat.cast_nonneg _, ?_⟩, fun B => ⟨_,rfl⟩, ?_⟩
  · intro p
    rw [collapse (fun K => (contribution T k p K : ℝ))]
    exact_mod_cast hr p
  · unfold objective
    rw [collapse]
    refine le_trans (Finset.sum_le_sum ?_) hcost
    intro i hi
    obtain ⟨_,_,_,hle⟩ := columnCost_spec G T price (hmem i hi)
    exact hle _ (hc i hi).2.2

theorem values_nonempty (hp : ∀ e, 0 ≤ price e)
    (feas : ∃ F, Physical.Forest G F ∧ Physical.Quota G F T k) :
    (values G T k price).Nonempty := by
  obtain ⟨F,hf,hq⟩ := feas
  obtain ⟨x,hx,_⟩ := primal_of_forest G T k price hp F hf hq
  exact ⟨_,x,hx,rfl⟩

theorem values_bdd (hp : ∀ e, 0 ≤ price e) : BddBelow (values G T k price) := by
  refine ⟨0,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  apply Finset.sum_nonneg
  intro K hK
  obtain ⟨F,_,he,_⟩ := columnCost_spec G T price hK
  exact mul_nonneg (hx.1 K hK) (he ▸
    (show 0 ≤ Physical.bill price F from Finset.sum_nonneg (fun e _ => hp e)))

theorem lp_le_forest (hp : ∀ e, 0 ≤ price e) (F : Finset E)
    (hf : Physical.Forest G F) (hq : Physical.Quota G F T k) :
    lp G T k price ≤ Physical.bill price F := by
  obtain ⟨x,hx,_,h⟩ := primal_of_forest G T k price hp F hf hq
  exact (csInf_le (values_bdd G T k price hp) ⟨x,hx,rfl⟩).trans h

theorem dual_le_lp (hp : ∀ e, 0 ≤ price e)
    (feas : ∃ F, Physical.Forest G F ∧ Physical.Quota G F T k)
    (hy : dual G T k price levels row y) :
    dualValue T k levels row y ≤ lp G T k price := by
  refine le_csInf (values_nonempty G T k price hp feas) ?_
  rintro _ ⟨x,hx,rfl⟩
  exact weak_duality G T k price levels row y hx hy

end KSum

/- Equivalence of the integral benchmark and the original graph objective.
   Implicit columns are exact Steiner costs on the original edge IDs. -/
namespace KSum

variable {V E : Type} [DecidableEq V] [DecidableEq E] [Fintype E]
variable (G : Network V E) (T : Finset V) (k : ℕ) (price : E → ℝ)

omit [DecidableEq V] in
theorem column_realized (hp : ∀ e, 0 ≤ price e) {K : Finset V} (h : K ∈ columns G T) :
    ∃ F, Physical.Forest G F ∧ spans G F K ∧ Physical.bill price F = columnCost G price K := by
  obtain ⟨U,hu,he,hmin⟩ := columnCost_spec G T price h
  obtain ⟨F,hf,hforest,hr⟩ := Physical.forest_spanning G U
  have hsp : spans G F K := fun u a v b => (hr u v).mpr (hu u a v b)
  exact ⟨F,hforest,hsp,le_antisymm ((Finset.sum_le_sum_of_subset_of_nonneg hf
    (fun e _ _ => hp e)).trans_eq he) (hmin F hsp)⟩

omit [Fintype E] in
/-- Every nonnegative feasible primal has a support that suffices for
    connectivity, regardless of how small its positive entries are. -/
theorem support_cover (x : Finset V → ℝ) (hx : primal G T k x)
    (U : Finset E) (hu : ∀ K ∈ columns G T, 0 < x K → spans G U K) :
    ∃ r ≤ k, Physical.Quota G U T r := by
  let p := Kruskal.label (Kruskal.mergers G U.toList)
  have he (a b : V) : p a = p b ↔ Physical.Reach G U a b := by
    simp only [p,Kruskal.label_eq,Finset.toList_toFinset]
  obtain ⟨R,hR⟩ := Physical.representatives_exist G U T
  have hr : R.card ≤ parts T p := by
    have hi : Set.InjOn p (R : Set V) :=
      fun a ha b hb e => hR.separate a ha b hb ((he a b).mp e)
    exact (Finset.card_image_of_injOn hi).symm.le.trans
      (Finset.card_le_card (Finset.image_mono p hR.subset))
  have hz : (∑ K ∈ columns G T, x K * (contribution T k p K : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun K hK => ?_
    rcases (hx.1 K hK).eq_or_lt with h0|hpos
    · rw [← h0, zero_mul]
    have ht : parts K p ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      obtain ⟨u,hu',rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v,hv',rfl⟩ := Finset.mem_image.mp hb
      exact (he u v).mpr (hu K hK hpos u hu' v hv')
    rw [contribution,Nat.sub_eq_zero_of_le ht,min_eq_right (Nat.zero_le _),
      Nat.cast_zero,mul_zero]
  have hd : demand T k p ≤ 0 := by exact_mod_cast (hx.2 p).trans_eq hz
  unfold demand at hd
  exact ⟨R.card,by omega,R,hR,rfl⟩

theorem forest_of_integral (hp : ∀ e, 0 ≤ price e) (hk : k ≤ T.card)
    (x : Finset V → ℝ) (hx : primal G T k x)
    (integral : ∀ K ∈ columns G T, ∃ n : ℕ, x K = n) :
    ∃ F, Physical.Forest G F ∧ Physical.Quota G F T k ∧
      Physical.bill price F ≤ objective G T price x := by
  classical
  let C := columns G T
  let paths (K : Finset V) :=
    if h : K ∈ C then Classical.choose (column_realized G T price hp h) else ∅
  have spec (K : Finset V) (hK : K ∈ C) :
      spans G (paths K) K ∧ Physical.bill price (paths K) = columnCost G price K := by
    rw [show paths K = _ from dite_eq_left hK]
    exact (Classical.choose_spec (column_realized G T price hp hK)).2
  let S := C.filter (fun K => 0 < x K)
  have hq := support_cover G T k x hx (S.biUnion paths) (by
    intro K hK hpos u hu v hv
    refine Physical.reach_mono G ?_ ((spec K hK).1 u hu v hv)
    exact fun i hi => Finset.mem_biUnion.mpr ⟨K,Finset.mem_filter.mpr ⟨hK,hpos⟩,hi⟩)
  obtain ⟨F,_,hf,hquota,hbill⟩ := Physical.recover_exact_forest G hk hq price (fun e _ => hp e)
  refine ⟨F,hf,hquota,hbill.trans ((Physical.bill_paths_le S paths price hp).trans ?_)⟩
  unfold objective
  have heq : (∑ K ∈ S, x K * columnCost G price K) =
      ∑ K ∈ C, x K * columnCost G price K := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro K hK hn
    have h0 : x K = 0 := le_antisymm (le_of_not_gt
      (fun e => hn (Finset.mem_filter.mpr ⟨hK,e⟩))) (hx.1 _ hK)
    rw [h0, zero_mul]
  refine le_trans ?_ heq.le
  refine Finset.sum_le_sum fun K hK => ?_
  obtain ⟨hcol,hpos⟩ := Finset.mem_filter.mp hK
  obtain ⟨n,hn⟩ := integral K hcol
  have hn' : (1:ℝ) ≤ x K := by
    rw [hn] at hpos ⊢
    have hn0 : 0 < n := by exact_mod_cast hpos
    exact_mod_cast Nat.succ_le_of_lt hn0
  rw [← (spec K hcol).2]
  exact le_mul_of_one_le_left (Finset.sum_nonneg fun e _ => hp e) hn'

theorem integral_optimum (hp : ∀ e, 0 ≤ price e) (hk : k ≤ T.card)
    (F : Finset E) (ho : Physical.Optimal G T k price F) :
    IsLeast {q | ∃ x : Finset V → ℝ, primal G T k x ∧
      (∀ K ∈ columns G T, ∃ n : ℕ, x K = n) ∧ objective G T price x = q}
      (Physical.bill price F) := by
  have hmin (x : Finset V → ℝ) (hx : primal G T k x)
      (hi : ∀ K ∈ columns G T, ∃ n : ℕ, x K = n) :
      Physical.bill price F ≤ objective G T price x := by
    obtain ⟨A,hA,hq,hbill⟩ := forest_of_integral G T k price hp hk x hx hi
    exact (ho.2.2 A hA hq).trans hbill
  obtain ⟨x,hx,hi,hle⟩ := primal_of_forest G T k price hp F ho.1 ho.2.1
  refine ⟨⟨x,hx,fun K _ => hi K, le_antisymm hle (hmin x hx (fun K _ => hi K))⟩,?_⟩
  rintro _ ⟨z,hz,hi',rfl⟩
  exact hmin z hz hi'

end KSum
