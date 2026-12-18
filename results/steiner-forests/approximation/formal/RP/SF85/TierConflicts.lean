import RP.SF85.Private

/-! The conflict deduction with rebates as large as a whole record. -/
namespace R85.Tier
noncomputable section
open Finset Module Submodule
open scoped Classical
variable {D R : Type} [Fintype D] [DecidableEq R]

theorem full_charge {A U T : Finset R} (hu : U ⊆ A) (ht : T ⊆ A) (hd : Disjoint U T)
    (w : R → Mask D) (key : Mask D → D) (y m : R → ℚ)
    (hy : ∀ i ∈ A, 0 ≤ y i) (hm : ∀ i ∈ T, m i ≤ 4)
    {j : Mask D} (hn : j (key j) ≠ 0) (hs : ∀ i ∈ U, w i ≠ j) :
    (∑ i ∈ U.filter (fun i => w i (key j) ≠ 0), y i) +
      (∑ i ∈ T.filter (fun i => w i (key j) ≠ 0), m i * y i/4) ≤
    offKey A w y key j + gross T w y m j := by
  let B := U.filter fun i => w i (key j) ≠ 0
  let C := T.filter fun i => w i (key j) ≠ 0 ∧ w i ≠ j
  have dis : Disjoint B C := disjoint_left.mpr fun _ h1 h2 =>
    disjoint_left.mp hd (mem_filter.mp h1).1 (mem_filter.mp h2).1
  have sub : B ∪ C ⊆ A.filter (fun i => w i (key j) ≠ 0 ∧ w i ≠ j) := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact mem_filter.mpr ⟨hu (mem_filter.mp h).1,(mem_filter.mp h).2,hs _ (mem_filter.mp h).1⟩
    · exact mem_filter.mpr ⟨ht (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have h1 := sum_le_sum_of_subset_of_nonneg (f:=y) sub
    (fun i hi _ => hy i (mem_filter.mp hi).1)
  rw [sum_union dis] at h1
  have h2 : ∑ i ∈ C, m i * y i / 4 ≤ ∑ i ∈ C, y i := by
    apply sum_le_sum
    intro i hi
    have hx := (mem_filter.mp hi).1
    linarith only [mul_le_mul_of_nonneg_right (hm i hx) (hy _ (ht hx)),hy _ (ht hx)]
  have hh := fiber_off T w (fun i => m i*y i/4) key hn
  unfold offKey at hh ⊢
  rw [← hh]
  unfold gross
  have eq : (∑ i ∈ fiber T w j, m i * y i) / 4 =
      ∑ i ∈ fiber T w j, m i * y i / 4 := by simp only [div_eq_mul_inv,sum_mul]
  rw [eq,← add_assoc]
  exact add_le_add_left (le_trans (add_le_add_right h2 _) h1) _

theorem full_conflicts {A U T : Finset R} {w : R → Mask D} {y m : R → ℚ}
    (key : Mask D → D) (K : Mask D → Finset R) (L : Finset (Mask D))
    (hu : U ⊆ A) (ht : T ⊆ A) (dis : Disjoint U T)
    (hy : ∀ i ∈ A, 0 ≤ y i) (hm : ∀ i ∈ T, 0 ≤ m i ∧ m i ≤ 4)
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
  have hs := sum_le_sum (s:=S) (fun j hj => full_charge (hb.trans hu) (hc.trans ht) hh
    w key y m hy (fun i hi => (hm i (hc hi)).2) (hn j (ha j hj))
    (fun i hi => sep j (ha j hj) i (hb hi)))
  rw [sum_add_distrib] at hs
  have eq : (∑ i ∈ spare C w S key, m i*y i)/4 =
      ∑ i ∈ spare C w S key, m i*y i/4 := by simp only [div_eq_mul_inv,sum_mul]
  rw [hp,sum_sub_distrib,eq]
  unfold S B C at *
  linarith only [hB,hC,hs]

omit [DecidableEq R] in
theorem full_bounds {A U T : Finset R} {w : R → Mask D} {y m : R → ℚ}
    (key : Mask D → D) (K : Mask D → Finset R) (j : Mask D)
    (hu : U ⊆ A) (ht : T ⊆ A) (dis : Disjoint U T)
    (hy : ∀ i ∈ A, 0 ≤ y i) (hm : ∀ i ∈ T, 0 ≤ m i ∧ m i ≤ 4)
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
end R85.Tier

