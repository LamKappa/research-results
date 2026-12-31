import KSum.Witness

/- Extending the bounded-height inequalities to arbitrary physical columns. -/
namespace KSum

variable {V E : Type} [DecidableEq V] [DecidableEq E]

private theorem union_parts_bound (A B X Y : Finset V)
    (hx : X ⊆ A) (hy : Y ⊆ B) (a b : ℕ)
    (h1 : A.card ≤ X.card + a) (h2 : B.card ≤ Y.card + b) :
    (A ∪ B).card ≤ (X ∪ Y).card + (a+b) := by
  have h := Finset.card_le_card (Finset.inter_subset_inter hx hy)
  have h₁ := Finset.card_union_add_card_inter A B
  have h₂ := Finset.card_union_add_card_inter X Y
  omega

open BTree

noncomputable def names (p : V → V) (t : BTree V) := t.labels.toFinset.image p

private theorem head_names_subset (h d : ℕ) (p : V → V) (t : BTree V) :
    names p (bands h t d).1 ⊆ names p t := by
  apply Finset.image_mono
  exact fun v hv => List.mem_toFinset.mpr
    (piece_labels_subset h t d List.mem_cons_self v (List.mem_toFinset.mp hv))

private theorem band_rank (h d : ℕ) (p : V → V) (t : BTree V) :
    (names p t).card ≤ (names p (bands h t d).1).card +
      ((bands h t d).2.map (fun a => (names p a).card - 1)).sum := by
  induction t generalizing d with
  | tip v => simp [bands]
  | fork v l a r b il ir =>
    have un (u w : BTree V) (c e : ℝ) :
        names p (.fork v u c w e) = names p u ∪ names p w := by
      simp only [names, labels, List.toFinset_append, Finset.image_union]
    cases d with
    | zero =>
      simp only [bands, un, List.map_cons, List.sum_cons, List.map_append, List.sum_append]
      have sub (u : BTree V) : names p (.tip u.rep) ⊆ names p u := by
        apply Finset.image_mono
        simpa [labels] using rep_mem u
      rw [← Nat.add_assoc ((names p (bands h l (h-1)).1).card - 1)]
      apply union_parts_bound _ _ _ _ (sub l) (sub r)
      · have hh := il (h-1)
        simp [names,labels] at hh ⊢
        omega
      · have hh := ir (h-1)
        simp [names,labels] at hh ⊢
        omega
    | succ d =>
      simp only [bands, un, List.map_append, List.sum_append]
      exact union_parts_bound _ _ _ _ (head_names_subset h d p l) (head_names_subset h d p r)
        _ _ (il d) (ir d)

theorem cap_sum (d : ℕ) (l : List ℕ) :
    min d l.sum ≤ (l.map (min d)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    omega

theorem band_contribution (T : Finset V) (k : ℕ) (p : V → V) (t : BTree V)
    (h d : ℕ) :
    contribution T k p t.labels.toFinset ≤
      ((pieces h t d).map (fun a => contribution T k p a.labels.toFinset)).sum := by
  let r (a : BTree V) := (names p a).card - 1
  have hcard : (names p (bands h t d).1).card > 0 := by
    apply Finset.card_pos.mpr
    exact ⟨_, Finset.mem_image_of_mem p (List.mem_toFinset.mpr (rep_in_head h t d))⟩
  have hraw : r t ≤ ((pieces h t d).map r).sum := by
    have hband := band_rank h d p t
    simp only [pieces, List.map_cons, List.sum_cons, r]
    omega
  have heq := (min_le_min (le_refl (demand T k p)) hraw).trans
    (cap_sum _ ((pieces h t d).map r))
  rw [List.map_map] at heq
  exact heq

variable {I : Type}

/-- Dual left side of one column, written using an arbitrary finite family of rows. -/
noncomputable def charge (T : Finset V) (k : ℕ)
    (U : Finset I) (row : I → V → V) (y : I → ℝ) (K : Finset V) :=
  ∑ i ∈ U, y i * (contribution T k (row i) K : ℝ)

private theorem list_charge (T : Finset V) (k : ℕ)
    (U : Finset I) (row : I → V → V) (y : I → ℝ) (ps : List (BTree V)) :
    ∑ i ∈ U, y i * (((ps.map (fun a => contribution T k (row i) a.labels.toFinset)).sum : ℕ) : ℝ) =
     (ps.map (fun a => charge T k U row y a.labels.toFinset)).sum := by
  induction ps with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add, Finset.sum_add_distrib]
    rw [ih]
    rfl

/-- The cap continues to hold when a tree is cut by depth bands. -/
theorem charge_bands (T : Finset V) (k : ℕ)
    (U : Finset I) (row : I → V → V) (y : I → ℝ) (hy : ∀ i ∈ U, 0 ≤ y i)
    (t : BTree V) (h d : ℕ) :
    charge T k U row y t.labels.toFinset ≤
      ((pieces h t d).map (fun a => charge T k U row y a.labels.toFinset)).sum := by
  rw [← list_charge]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (band_contribution T k (row i) t h d)) (hy i hi)

omit [DecidableEq V] in
private theorem sum_cost_bound (ps : List (BTree V)) (f : BTree V → ℝ) (r : ℝ)
    (hf : ∀ p ∈ ps, f p ≤ r * p.cost) :
    (ps.map f).sum ≤ r * (ps.map cost).sum := by
  induction ps with
  | nil => simp
  | cons a ps ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    exact add_le_add (hf a List.mem_cons_self) (ih fun t ht => hf t (List.mem_cons_of_mem _ ht))

/-- From the small-piece bound of (9) to an inequality for each actual LP
    column, including the case that the column rank exceeds the budget. -/
theorem extend_columns [Fintype E] (G : Network V E)
    (price : E → ℝ) (hp : ∀ e, 0 ≤ price e) (T : Finset V) (k h : ℕ) (hh : 0 < h)
    (U : Finset I) (row : I → V → V) (y : I → ℝ) (hy : ∀ i ∈ U, 0 ≤ y i)
    (r : ℝ) (hr : 0 ≤ r)
    (small : ∀ t : BTree V, t.Routed (Normalize.Route G price) →
      t.height ≤ h → t.labels.toFinset ⊆ T →
      charge T k U row y t.labels.toFinset ≤ r * t.cost)
    (K : Finset V) (hc : K ∈ columns G T) :
    charge T k U row y K ≤ r * (1 + 1 / (h : ℝ)) * columnCost G price K := by
  obtain ⟨hk,hn,_⟩ := (mem_columns G T).mp hc
  obtain ⟨F,hf,he,_⟩ := columnCost_spec G T price hc
  obtain ⟨L,hL,hl,hreach⟩ := Physical.forest_spanning G F
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < K.card from by omega)
  obtain ⟨t,stem,hgood,hstem,_,hroute,hcost,_,hlabs⟩ :=
    Normalize.rooted_normalization G price hp K L x hl ⟨x,hx,.refl⟩
  have hlabels : t.labels.toFinset = K := by
    ext z
    rw [List.mem_toFinset,hlabs]
    exact ⟨And.left, fun hz => ⟨hz,(hreach _ _).mpr (hf _ hx _ hz)⟩⟩
  have hbound : t.cost ≤ columnCost G price K :=
    ((le_add_of_nonneg_left hstem).trans hcost).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg hL (fun e _ _ => hp e)).trans_eq he)
  cases h with
  | zero => omega
  | succ m =>
    obtain ⟨d,hd,hcheap,_⟩ := cheap_bounded_pieces t hgood m
    have hroute' := pieces_routed (Normalize.Route G price) (Normalize.route_zero G price)
      (fun a b => Normalize.route_add G price hp a b) (m+1) t d hroute
    have hsub : ∀ a ∈ pieces (m+1) t d, a.labels.toFinset ⊆ T := by
      intro a ha z hz
      apply hk
      rw [← hlabels]
      exact List.mem_toFinset.mpr
        (piece_labels_subset _ _ _ ha z (List.mem_toFinset.mp hz))
    have step := charge_bands T k U row y hy t (m+1) d
    rw [hlabels] at step
    refine step.trans ((sum_cost_bound _ _ r (fun a ha =>
      small a (hroute' a ha) (pieces_height t hd a ha) (hsub a ha))).trans ?_)
    rw [mul_assoc r]
    exact mul_le_mul_of_nonneg_left (hcheap.trans (mul_le_mul_of_nonneg_left hbound
      (by positivity))) hr

end KSum

/-! Right-endpoint sampling for rational share refunds.
The range is selected from the target's own largest share. The competing
refund need not lie in this range. Only its sampled counts are used. -/

namespace KSum.Grid

/-- Right endpoint of interval i in the uniform M-cell partition of [0,W]. -/
def point (W : ℚ) (M : ℕ) (i : Fin M) : ℚ := W * (i.val + 1 : ℚ) / M

/-- Sum of the widths of those intervals whose right endpoint is at most x. -/
private def credit (d x : ℚ) (n : ℕ) : ℚ :=
  ∑ j ∈ Finset.range n, if d * (j + 1 : ℚ) ≤ x then d else 0

private theorem credit_full {d x : ℚ} (hd : 0 ≤ d) (n : ℕ) (hx : d * n ≤ x) :
    credit d x n = d * n := by
  calc
    _ = ∑ _j ∈ Finset.range n, d := by
      apply Finset.sum_congr rfl
      intro j hj
      have hle : (j : ℚ) + 1 ≤ n := by
        exact_mod_cast (show j + 1 ≤ n from Finset.mem_range.mp hj)
      exact ite_eq_left ((mul_le_mul_of_nonneg_left hle hd).trans hx)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

/-- The grid never overestimates a nonnegative share. For a share within
the grid, the error is at most one cell width, including at exact endpoints. -/
private theorem credit_bounds {d x : ℚ} (hd : 0 ≤ d) (hx : 0 ≤ x) (n : ℕ) :
    credit d x n ≤ x ∧ (x ≤ d * n → x ≤ credit d x n + d) := by
  induction n with
  | zero => simp [credit, hx]; exact fun h => h.trans hd
  | succ n ih =>
    by_cases hfull : d * (↑(n + 1 : ℕ) : ℚ) ≤ x
    · rw [credit_full hd _ hfull]
      exact ⟨hfull, fun h => h.trans (le_add_of_nonneg_right hd)⟩
    · have hlt := lt_of_not_ge hfull
      rw [Nat.cast_succ] at hlt
      have heq : credit d x (n + 1) = credit d x n := by
        unfold credit
        rw [Finset.sum_range_succ, ite_eq_right (not_le.mpr hlt), add_zero]
      rw [heq]
      refine ⟨ih.1, fun _ => ?_⟩
      rcases le_total x (d * n) with hle | hge
      · exact ih.2 hle
      · rw [credit_full hd _ hge]
        simpa only [mul_add, mul_one] using hlt.le

variable {J : Type}

/-- Area of the sampled count curve, with no restriction on the largest
weight in D. -/
private def area (w : J → ℚ) (D : Finset J) (W : ℚ) (M : ℕ) : ℚ :=
  ∑ i : Fin M, ((D.filter (fun j => point W M i ≤ w j)).card : ℚ) * (W / M)

private theorem area_eq (w : J → ℚ) (D : Finset J) (W : ℚ) (M : ℕ) :
    area w D W M = ∑ j ∈ D, credit (W / M) (w j) M := by
  calc
    _ = ∑ i : Fin M, ∑ j ∈ D, if point W M i ≤ w j then W / M else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      have heq (i : Fin M) : point W M i = (W / M) * (i.val + 1 : ℚ) := by
        unfold point
        ring
      simp only [heq]
      exact Fin.sum_univ_eq_sum_range
        (fun i => if W / M * (i + 1 : ℚ) ≤ w j then W / M else 0) M

private theorem area_le {w : J → ℚ} {D : Finset J} {W : ℚ} (M : ℕ)
    (hW : 0 ≤ W) (hw : ∀ j ∈ D, 0 ≤ w j) :
    area w D W M ≤ ∑ j ∈ D, w j := by
  rw [area_eq]
  exact Finset.sum_le_sum fun j hj => (credit_bounds (by positivity) (hw j hj) M).1

private theorem le_area_add {w : J → ℚ} {D : Finset J} {W : ℚ} {M : ℕ}
    (hm : 0 < M) (hW : 0 ≤ W) (hw : ∀ j ∈ D, 0 ≤ w j) (hmax : ∀ j ∈ D, w j ≤ W) :
    ∑ j ∈ D, w j ≤ area w D W M + (D.card : ℚ) * (W / M) := by
  have hmul : W / (M : ℚ) * M = W := div_mul_cancel₀ W (by positivity)
  calc
    _ ≤ ∑ j ∈ D, (credit (W / M) (w j) M + W / M) := by
      apply Finset.sum_le_sum
      intro j hj
      exact (credit_bounds (by positivity) (hw j hj) M).2 (hmul.symm ▸ hmax j hj)
    _ = _ := by rw [area_eq, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

private theorem area_mono {w : J → ℚ} {D D' : Finset J} {W : ℚ} {M : ℕ} (hW : 0 ≤ W)
    (hdom : ∀ i : Fin M, (D.filter (fun j => point W M i ≤ w j)).card ≤
      (D'.filter (fun j => point W M i ≤ w j)).card) :
    area w D W M ≤ area w D' W M := by
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hdom i)) (by positivity)

/-- Rational version. One u works simultaneously for all competing
subsets. The comparison imposes no cardinality cap on those competitors. -/
theorem compare_rat (S D : Finset J) (w : J → ℚ) (h : ℕ) (hh : 0 < h) (hD : D ⊆ S)
    (hw : ∀ j ∈ S, 0 ≤ w j) (hn : D.card ≤ 2 ^ h) (hne : S.Nonempty) :
    ∃ u ∈ S, ∀ D' : Finset J, D' ⊆ S →
      (∀ i : Fin (2^h*h),
        (D.filter (fun j => point (w u) (2^h*h) i ≤ w j)).card ≤
        (D'.filter (fun j => point (w u) (2^h*h) i ≤ w j)).card) →
      (1 - 1 / (h:ℚ)) * (∑ j ∈ D, w j) ≤ ∑ j ∈ D', w j := by
  have nonneg (A : Finset J) (hA : A ⊆ S) : 0 ≤ ∑ j ∈ A, w j :=
    Finset.sum_nonneg fun j hj => hw j (hA hj)
  rcases Finset.eq_empty_or_nonempty D with rfl | hd
  · obtain ⟨u,hu⟩ := hne
    refine ⟨u,hu,?_⟩
    intro D' hD' _
    simpa using nonneg D' hD'
  obtain ⟨u,hu,hmax⟩ := Finset.exists_max_image D w hd
  refine ⟨u,hD hu,?_⟩
  intro D' hD' hdom
  have hwD (j : J) (hj : j ∈ D) := hw j (hD hj)
  have hwD' (j : J) (hj : j ∈ D') := hw j (hD' hj)
  have hW := hwD u hu
  by_cases hzero : w u = 0
  · have hsum : ∑ j ∈ D, w j = 0 :=
      Finset.sum_eq_zero (fun j hj => le_antisymm ((hmax j hj).trans hzero.le) (hwD j hj))
    rw [hsum, mul_zero]
    exact nonneg D' hD'
  let M := 2 ^ h * h
  have hm : 0 < M := by unfold M; positivity
  have loss : (D.card : ℚ) * (w u / M) ≤ (1 / (h : ℚ)) * (∑ j ∈ D, w j) := by
    calc
      _ ≤ ((2 ^ h : ℕ) : ℚ) * (w u / M) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)
      _ = (1 / (h : ℚ)) * w u := by
        unfold M
        push_cast
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.single_le_sum hwD hu) (by positivity)
  have sampled := le_area_add hm hW hwD hmax
  have dominate : area w D (w u) M ≤ ∑ j ∈ D', w j :=
    (area_mono hW hdom).trans (area_le M hW hwD')
  linarith only [loss, sampled, dominate]

/-- Grid refund comparison in the real-valued cost ledger. -/
theorem compare {J : Type} [DecidableEq J] (S D : Finset J) (w : J → ℚ) (h : ℕ)
    (hh : 0 < h) (hD : D ⊆ S) (hw : ∀ j ∈ S, 0 ≤ w j) (hn : D.card ≤ 2 ^ h)
    (hne : S.Nonempty) :
    ∃ u ∈ S, ∀ D' : Finset J, D' ⊆ S →
      (∀ i : Fin (2^h*h),
        (D.filter (fun j => point (w u) (2^h*h) i ≤ w j)).card ≤
        (D'.filter (fun j => point (w u) (2^h*h) i ≤ w j)).card) →
      (1 - 1 / (h:ℝ)) * (∑ j ∈ D, (w j:ℝ)) ≤ ∑ j ∈ D', (w j:ℝ) := by
  obtain ⟨u,hu,good⟩ := compare_rat S D w h hh hD hw hn hne
  refine ⟨u,hu,?_⟩
  intro D' hD' hdom
  have hrat := (Rat.cast_le (K := ℝ)).mpr (good D' hD' hdom)
  push_cast at hrat
  exact hrat

end KSum.Grid

/- Executable finite prices. A row records the cut immediately before
   its right endpoint t. Repeated share values yield just one row.
   Truncating the weights at the bottom represents removing [0, μ). -/
namespace KSum.Cert

variable {V E : Type} [DecidableEq V]

def part (S : List (V × V)) (w : V × V → ℚ) (t : ℚ) : V → V :=
  Kruskal.label (Kruskal.mergers (pairs V) (S.filter fun j => decide (w j < t)))

theorem part_induces (S : List (V × V)) (w : V × V → ℚ) (t : ℚ) :
    induces (light S.toFinset w t) (part S w t) := by
  intro u v
  simp [part, Kruskal.label_eq, List.toFinset_filter, light]

theorem part_chain (S : List (V × V)) (w : V × V → ℚ) (T : Finset V)
    (a b : ℚ) (h : a ≤ b) : refines T (part S w a) (part S w b) := by
  intro u _ v _ hu
  have mono : light S.toFinset w a ⊆ light S.toFinset w b := by
    intro j hj
    obtain ⟨hj,hle⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hj,lt_of_lt_of_le hle h⟩
  exact (part_induces S w b u v).mpr
    (Physical.reach_mono _ mono ((part_induces S w a u v).mp hu))

theorem same_parts (K : Finset V) (p q : V → V)
    (he : ∀ u v, p u = p v ↔ q u = q v) : parts K p = parts K q := by
  induction K using Finset.induction_on with
  | empty => simp [parts]
  | insert x K _ ih =>
    have hf : p x ∈ K.image p ↔ q x ∈ K.image q := by
      simp only [Finset.mem_image, he]
    unfold parts at *
    rw [Finset.image_insert, Finset.image_insert]
    by_cases a : p x ∈ K.image p
    · rw [Finset.insert_eq_of_mem a, Finset.insert_eq_of_mem (hf.mp a)]
      exact ih
    · rw [Finset.card_insert_of_notMem a, Finset.card_insert_of_notMem (mt hf.mpr a), ih]

theorem same_contribution (T K : Finset V) (k : ℕ) (p q : V → V)
    (he : ∀ u v, p u = p v ↔ q u = q v) :
    contribution T k p K = contribution T k q K := by
  unfold contribution demand
  rw [same_parts T p q he, same_parts K p q he]

def heavy (D : Finset (V × V)) (w : V × V → ℚ) (t : ℚ) :=
  D.filter (fun j => t ≤ w j)

def exactCuts (T : Finset V) (k : ℕ) (S : List (V × V)) (w : V × V → ℚ)
    (K : Finset V) (D : Finset (V × V)) : Prop :=
  ∀ t, (heavy D w t).card = contribution T k (part S w t) K

theorem exactCuts_of_real (T : Finset V) (k : ℕ) (S : List (V × V)) (w : V × V → ℚ)
    (K : Finset V) (D : Finset (V × V)) (hD : D ⊆ S.toFinset)
    (hx : ∀ t : ℝ, (D \ light S.toFinset (fun j => (w j : ℝ)) t).card =
      contribution T k (cut S.toFinset (fun j => (w j : ℝ)) t) K) :
    exactCuts T k S w K D := by
  intro t
  let g := fun j => (w j : ℝ)
  have he : light S.toFinset g t = light S.toFinset w t := by
    ext j
    simp [light, g]
  have ha : heavy D w t = D \ light S.toFinset g t := by
    rw [he]
    ext j
    by_cases hj : j ∈ D
    · simp [hj, heavy, light, hD hj]
    · simp [hj, heavy]
  rw [ha, hx]
  apply same_contribution
  intro u v
  rw [cut_induces, part_induces, he]

def total (S : List (V × V)) (w : V × V → ℚ) : ℚ :=
  ∑ j ∈ S.toFinset, w j

def toll (h : ℕ) (S : List (V × V)) (w : V × V → ℚ) : ℚ :=
  total S w / ((h:ℚ) * S.toFinset.card)

def shave (w : V × V → ℚ) (μ : ℚ) (j : V × V) : ℚ := max (w j - μ) 0

def lens (S : List (V × V)) (w : V × V → ℚ) : Finset ℚ :=
  S.toFinset.image w

theorem sliceSum (S : List (V × V)) (w : V × V → ℚ) {D : Finset (V × V)}
    (hD : D ⊆ S.toFinset) :
    ∑ t ∈ lens S w, width (lens S w) t * ((heavy D w t).card : ℚ) =
      ∑ j ∈ D, w j := by
  calc
    _ = ∑ t ∈ lens S w, ∑ j ∈ D, if t ≤ w j then width (lens S w) t else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        rfl
    _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        rw [← Finset.sum_filter]
        exact width_telescope _ (Finset.mem_image_of_mem w (hD hj))

theorem width_zero (S : List (V × V)) (w : V × V → ℚ)
    (hw : ∀ j ∈ S.toFinset, 0 ≤ w j) : width (lens S w) 0 = 0 := by
  have h : ¬ ((lens S w).filter (· < 0)).Nonempty := by
    rintro ⟨t,ht⟩
    obtain ⟨ht,hn⟩ := Finset.mem_filter.mp ht
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
    exact (hw _ hj).not_gt hn
  simp only [width,lower,dite_eq_right h,sub_zero]

theorem width_pos_part (S : List (V × V)) (w : V × V → ℚ) (μ : ℚ) {t : ℚ}
    (ht : 0 < t) :
    part S (shave w μ) t = part S w (t+μ) := by
  have h (j) : shave w μ j < t ↔ w j < t+μ := by
    simp only [shave,max_lt_iff,ht,and_true,sub_lt_iff_lt_add]
  unfold part
  simp only [h]

theorem clipped_column (T K : Finset V) (k : ℕ) (S : List (V × V)) (w : V × V → ℚ)
    (D : Finset (V × V)) (hD : D ⊆ S.toFinset) (hd : exactCuts T k S w K D) (μ : ℚ) :
    let g := shave w μ
    charge T k (lens S g) (part S g) (fun t => ((width (lens S g) t : ℚ) : ℝ)) K =
      ∑ j ∈ D, (g j : ℝ) := by
  let g := shave w μ
  have hg (j) (_ : j ∈ S.toFinset) : 0 ≤ g j := le_max_right _ _
  have rhs := congrArg (fun x : ℚ => (x : ℝ)) (sliceSum S g hD)
  push_cast at rhs
  refine Eq.trans ?_ rhs
  apply Finset.sum_congr rfl
  intro t ht
  rcases eq_or_ne t 0 with rfl | hn
  · simp only [g,width_zero S (shave w μ) hg, Rat.cast_zero, zero_mul]
  have hpos : 0 < t := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ht
    exact lt_of_le_of_ne (hg j hj) hn.symm
  have he : heavy D g t = heavy D w (t+μ) := by
    ext j
    simp only [heavy, Finset.mem_filter, g, shave, le_max_iff, hpos.not_ge, or_false,
      le_sub_iff_add_le]
  rw [he,hd,width_pos_part S w μ hpos]

theorem cuts_exist (T K : Finset V) (k h : ℕ) (S : List (V × V)) (w : V × V → ℚ)
    (hk : K ⊆ T) (hne : K.Nonempty) (hsize : K.card ≤ 2 ^ h)
    (hf : Physical.Forest (pairs V) S.toFinset) (hi : inside S.toFinset T)
    (hc : S.toFinset.card = T.card - k) (hw : ∀ j ∈ S.toFinset, 0 ≤ w j) :
    ∃ D ⊆ S.toFinset, D.card ≤ 2 ^ h ∧ exactCuts T k S w K D := by
  let A := K ×ˢ K
  have hin : inside A K := fun _ hj => Finset.mem_product.mp hj
  have hs : spans (pairs V) A K := by
    intro a ha b hb
    have he : (a,b) ∈ A := Finset.mem_product.mpr ⟨ha,hb⟩
    exact .tail .refl ⟨(a,b), by simp [Physical.active, he], Or.inl rfl⟩
  obtain ⟨D,_,hD,_,_,_,_,he,_⟩ :=
    refund_exact T K k S.toFinset A (fun j => (w j : ℝ)) hk hne hf hi hc hin hs
  have hd := exactCuts_of_real T k S w K D hD he
  refine ⟨D,hD,?_,hd⟩
  have eq : heavy D w 0 = D := Finset.filter_eq_self.mpr fun _ hj => hw _ (hD hj)
  have hm := hd 0
  rw [eq,contribution] at hm
  have hbound : parts K (part S w 0) ≤ K.card := Finset.card_image_le
  omega

theorem sum_shave_bound (S : List (V × V)) (w : V × V → ℚ) (D : Finset (V × V))
    (hD : D ⊆ S.toFinset) (hw : ∀ j ∈ S.toFinset, 0 ≤ w j)
    (μ : ℚ) (hμ : 0 ≤ μ) :
    (∑ j ∈ D, (shave w μ j : ℝ)) = 0 ∨
      (∑ j ∈ D, (shave w μ j : ℝ)) + μ ≤ ∑ j ∈ D, (w j : ℝ) := by
  by_cases h : ∃ j ∈ D, μ < w j
  · obtain ⟨j,hj,hj'⟩ := h
    right
    have hsub : ∀ i ∈ D, 0 ≤ (w i : ℝ) - (shave w μ i : ℝ) := by
      intro i hi
      exact sub_nonneg.mpr (Rat.cast_le.mpr
        (max_le (sub_le_self _ hμ) (hw i (hD hi))))
    have hle := Finset.single_le_sum hsub hj
    have h1 : (w j : ℝ) - (shave w μ j : ℝ) = μ := by
      rw [shave,max_eq_left (sub_nonneg.mpr hj'.le),Rat.cast_sub]
      ring
    rw [h1,Finset.sum_sub_distrib] at hle
    linarith
  · left
    apply Finset.sum_eq_zero
    intro i hi
    have hle : w i ≤ μ := le_of_not_gt (fun hlt => h ⟨i,hi,hlt⟩)
    rw [shave,max_eq_right (sub_nonpos.mpr hle),Rat.cast_zero]

theorem sum_shave_lower (S : List (V × V)) (w : V × V → ℚ) (μ : ℚ) :
    (total S w : ℝ) - S.toFinset.card * (μ:ℝ) ≤ (total S (shave w μ) : ℝ) := by
  rw [total,total,Rat.cast_sum,Rat.cast_sum]
  rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Rat.cast_sub]
  exact Rat.cast_le.mpr (le_max_left _ _)

end KSum.Cert
