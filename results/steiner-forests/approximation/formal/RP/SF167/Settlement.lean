import RP.SF167.Conflicts
/-! Group all surviving records by public signature before deciding which
of the two mixed refunds to take. No maximization over individual slices. -/
namespace R67
noncomputable section
open Finset Module Submodule
open scoped Classical
variable {D R : Type} [Fintype D] [DecidableEq R]

def counted (A : Finset R) (w : R → Mask D) (L : Finset (Mask D)) :=
  A.filter fun i => w i ∈ L

def letterPay (A U T : Finset R) (w : R → Mask D) (y m : R → ℚ)
    (key : Mask D → D) (K : Mask D → Finset R) (j : Mask D) :=
  (∑ i ∈ fiber U w j, y i) +
    max (gross T w y m j) ((∑ i ∈ K j, y i)-offKey A w y key j)

def reserveSet (A T : Finset R) (w : R → Mask D) (y m : R → ℚ)
    (key : Mask D → D) (K : Mask D → Finset R) (L : Finset (Mask D)) :=
  L.filter (fun j => gross T w y m j < (∑ i ∈ K j, y i)-offKey A w y key j)

omit [DecidableEq R] in
theorem sum_counted (A : Finset R) (w : R → Mask D) (L : Finset (Mask D)) (y : R → ℚ) :
    (∑ j ∈ L, ∑ i ∈ fiber A w j, y i) = ∑ i ∈ counted A w L, y i :=
  sum_fiberwise_eq_sum_filter A L w y

omit [DecidableEq R] in
theorem gross_counted (T : Finset R) (w : R → Mask D) (L : Finset (Mask D)) (y m : R → ℚ) :
    (∑ j ∈ L, gross T w y m j) = ∑ i ∈ counted T w L, m i*y i/4 := by
  change (∑ j ∈ L, (∑ i ∈ fiber T w j, m i*y i)/4) = _
  simp only [div_eq_mul_inv,← sum_mul,sum_counted]

omit [DecidableEq R] in
theorem counted_fiber (T : Finset R) (w : R → Mask D) {L : Finset (Mask D)}
    {j : Mask D} (hj : j ∈ L) : fiber (counted T w L) w j = fiber T w j := by
  ext i
  simp only [fiber,counted,mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hj⟩,h.2⟩⟩

omit [DecidableEq R] in
theorem total_pay (A U T : Finset R) (w : R → Mask D) (y m : R → ℚ)
    (key : Mask D → D) (K : Mask D → Finset R) (L : Finset (Mask D)) :
    let S := reserveSet A T w y m key K L
    (∑ j ∈ L, letterPay A U T w y m key K j) =
    (∑ i ∈ counted U w L, y i) + (∑ i ∈ counted T w L, m i*y i/4) +
    ∑ j ∈ S, ((∑ i ∈ K j, y i) - (offKey A w y key j + gross (counted T w L) w y m j)) := by
  intro S
  unfold S reserveSet
  rw [← sum_counted,← gross_counted,sum_filter,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have he : gross (counted T w L) w y m j = gross T w y m j := by
    unfold gross
    rw [counted_fiber _ _ hj]
  rw [he,letterPay]
  split
  next h => rw [max_eq_right h.le]; ring
  next h => rw [max_eq_left (le_of_not_gt h)]; ring

omit [DecidableEq R] in
theorem reserve_pos {A T : Finset R} {w : R → Mask D} {y m : R → ℚ} {key : Mask D → D}
    {K : Mask D → Finset R} {L : Finset (Mask D)} {j : Mask D}
    (ht : T ⊆ A) (hy : ∀ i ∈ A, 0 ≤ y i) (hm : ∀ i ∈ T, 0 ≤ m i)
    (hj : j ∈ reserveSet A T w y m key K L) : (K j).Nonempty := by
  have hg : 0 ≤ gross T w y m j :=
    div_nonneg (sum_nonneg (fun i hi => mul_nonneg (hm _ (mem_filter.mp hi).1)
      (hy _ (ht (mem_filter.mp hi).1)))) (by norm_num)
  have hf : 0 ≤ offKey A w y key j := sum_nonneg fun i hi => hy i (mem_filter.mp hi).1
  rcases (K j).eq_empty_or_nonempty with he|he
  · have h1 := (mem_filter.mp hj).2
    rw [he,sum_empty] at h1
    linarith
  · exact he


theorem after_conflicts {A U T : Finset R} {w : R → Mask D} {y m : R → ℚ}
    (key : Mask D → D) (K : Mask D → Finset R) (L : Finset (Mask D))
    (hu : U ⊆ A) (ht : T ⊆ A) (dis : Disjoint U T)
    (hy : ∀ i ∈ A, 0 ≤ y i) (hm : ∀ i ∈ T, 0 ≤ m i ∧ m i ≤ 2)
    (hn : ∀ j, (K j).Nonempty → j (key j) ≠ 0)
    (sep : ∀ j, (K j).Nonempty → ∀ i ∈ U, w i ≠ j) :
    let S := reserveSet A T w y m key K L
    (∑ j ∈ L, letterPay A U T w y m key K j) ≤
      (∑ i ∈ spare (counted U w L) w S key, y i) +
      (∑ i ∈ spare (counted T w L) w S key, m i * y i)/4 +
      ∑ j ∈ S, ∑ i ∈ K j, y i := by
  intro S
  let B := counted U w L
  let C := counted T w L
  have hp := total_pay A U T w y m key K L
  have hb : B ⊆ U := filter_subset _ _
  have hc : C ⊆ T := filter_subset _ _
  have hh : Disjoint B C := Disjoint.mono hb hc dis
  have hm' : ∀ i ∈ C, 0 ≤ m i * y i/4 :=
    fun i hi => div_nonneg (mul_nonneg (hm _ (hc hi)).1 (hy _ (ht (hc hi)))) (by norm_num)
  have hB := lost_uniform (B:=B) w S key y (fun _ h => hy _ (hu (hb h)))
  have hC := lost_uniform w S key (fun i => m i*y i/4) hm'
  have ha : ∀ j ∈ S, (K j).Nonempty :=
    fun _ hj => reserve_pos ht hy (fun i hi => (hm i hi).1) hj
  have hs := sum_le_sum (s:=S) (fun j hj => key_charge (hb.trans hu) (hc.trans ht) hh
    w key y m hy (fun i hi => (hm i (hc hi)).2) (hn j (ha j hj))
    (fun i hi => sep j (ha j hj) i (hb hi)))
  rw [sum_add_distrib] at hs
  have eq : (∑ i ∈ spare C w S key, m i*y i)/4 =
      ∑ i ∈ spare C w S key, m i*y i/4 := by simp only [div_eq_mul_inv,sum_mul]
  rw [hp,sum_sub_distrib,eq]
  unfold S B C at *
  linarith only [hB,hC,hs]

omit [DecidableEq R] in
theorem pay_bounds {A U T : Finset R} {w : R → Mask D} {y m : R → ℚ}
    (key : Mask D → D) (K : Mask D → Finset R) (j : Mask D)
    (hu : U ⊆ A) (ht : T ⊆ A) (dis : Disjoint U T)
    (hy : ∀ i ∈ A, 0 ≤ y i) (hm : ∀ i ∈ T, 0 ≤ m i ∧ m i ≤ 2)
    (hk : K j ⊆ fiber A w j) (sep : ∀ i ∈ K j, i ∉ U) :
    0 ≤ letterPay A U T w y m key K j ∧
    letterPay A U T w y m key K j ≤ ∑ i ∈ fiber A w j, y i := by
  classical
  have h0 : 0 ≤ ∑ i ∈ fiber U w j, y i :=
    sum_nonneg fun _ hi => hy _ (hu (mem_filter.mp hi).1)
  have h1 : 0 ≤ gross T w y m j := by
    apply div_nonneg _ (by norm_num)
    apply sum_nonneg
    intro i hi
    exact mul_nonneg (hm _ (mem_filter.mp hi).1).1 (hy _ (ht (mem_filter.mp hi).1))
  have hu' : fiber U w j ⊆ fiber A w j := filter_subset_filter _ hu
  have ht' : fiber T w j ⊆ fiber A w j := filter_subset_filter _ ht
  have join (Z : Finset R) (hz : Z ⊆ fiber A w j) (hd : ∀ i ∈ Z, i ∉ U) :
      ∑ i ∈ fiber U w j, y i + ∑ i ∈ Z, y i ≤ ∑ i ∈ fiber A w j, y i := by
    rw [← sum_union (show Disjoint (fiber U w j) Z from disjoint_left.mpr
      fun i hi hi' => hd i hi' (mem_filter.mp hi).1)]
    exact sum_le_sum_of_subset_of_nonneg (union_subset hu' hz)
      (fun i hi _ => hy _ (mem_filter.mp hi).1)
  unfold letterPay
  refine ⟨add_nonneg h0 (h1.trans (le_max_left _ _)),?_⟩
  rw [add_max]
  apply max_le
  · apply le_trans _ (join _ ht' (fun i hi hu' => disjoint_left.mp dis hu' (mem_filter.mp hi).1))
    apply add_le_add_right
    unfold gross
    apply (div_le_iff₀ (by norm_num : (0:ℚ) < 4)).mpr
    rw [sum_mul]
    apply sum_le_sum
    intro i hi
    have hx := (mem_filter.mp hi).1
    linarith only [mul_le_mul_of_nonneg_right (hm _ hx).2 (hy _ (ht hx)),hy _ (ht hx)]
  · have ho : 0 ≤ offKey A w y key j := sum_nonneg fun _ hi => hy _ (mem_filter.mp hi).1
    linarith only [ho,join _ hk sep]

end
end R67
