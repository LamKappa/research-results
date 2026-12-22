import RP.SF167.SideScale
namespace R67.Parcel
noncomputable section
open Finset
open scoped Classical
variable {I : Type} [DecidableEq I] {A : Finset I} {y : I → ℚ}
    {i j a b n : ℕ}

def shifted (n i a : ℕ) := (a+i)/n

theorem interval_index (hn : 0 < n) (he : shifted n i a=shifted n i b) : a < b+n := by
  have h₁ := Nat.mod_add_div (a+i) n
  have h₂ := Nat.mod_add_div (b+i) n
  unfold shifted at he
  rw [he] at h₁
  have := Nat.mod_lt (a+i) hn
  omega

theorem shift_divides (h₁ : a ≤ b) (h₂ : b ≤ a+1)
    (he : shifted n i a ≠ shifted n i b) : n ∣ b+i := by
  have h : b=a+1 := by
    by_cases hab : b=a
    · exact (he (by rw [hab])).elim
    omega
  unfold shifted at he
  rw [h,Nat.add_right_comm,Nat.succ_div] at he
  rw [h,Nat.add_right_comm]
  by_contra h'
  simp [h'] at he

theorem only_shift (hi : i<n) (hj : j<n) (ha : a ≤ b+1) (hb : b ≤ a+1)
    (h1 : shifted n i a ≠ shifted n i b) (h2 : shifted n j a ≠ shifted n j b) :
    i=j := by
  have hs : ∃ l, n ∣ l+i ∧ n ∣ l+j := by
    rcases le_total a b with h|h
    · exact ⟨b,shift_divides h hb h1,shift_divides h hb h2⟩
    exact ⟨a,shift_divides h ha h1.symm,shift_divides h ha h2.symm⟩
  obtain ⟨l,hk,hl⟩ := hs
  have h3 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hk hl) (by omega)
  have h4 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_sub hl hk) (by omega)
  omega

theorem light_class (hn : 0 < n) {J : ℕ → Finset I}
    (hs : ∀ i < n, J i ⊆ A) (hd : ∀ i < n, ∀ j < n, i≠j → Disjoint (J i) (J j))
    (h : ∀ x ∈ A, 0 ≤ y x) :
    ∃ i < n, (∑ x ∈ J i, y x) ≤ (∑ x ∈ A, y x)/n := by
  let k := range n
  have hp : (↑k : Set ℕ).PairwiseDisjoint J :=
    fun _ hi _ hj hne => hd _ (mem_range.mp hi) _ (mem_range.mp hj) hne
  have hall : k.biUnion J ⊆ A := by
    intro x hx
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
    exact hs j (mem_range.mp hj) hx
  obtain ⟨i,hi,hmin⟩ := exists_min_image k (fun j => ∑ x ∈ J j, y x)
    (nonempty_range_iff.mpr hn.ne')
  have hh := sum_le_sum hmin
  rw [sum_const,nsmul_eq_mul,show k.card=n from card_range n,← sum_biUnion hp] at hh
  refine ⟨i,mem_range.mp hi,?_⟩
  rw [le_div_iff₀ (by exact_mod_cast hn : (0:ℚ)<n),mul_comm]
  exact hh.trans (sum_le_sum_of_subset_of_nonneg hall (fun _ h' _ => h _ h'))

theorem shifted_cells {u v : I → ℕ} (hn : 0 < n)
    (hu : ∀ x ∈ A, u x ≤ v x+1) (hv : ∀ x ∈ A, v x ≤ u x+1)
    (hy : ∀ x ∈ A, 0 ≤ y x) :
    ∃ i < n, ∃ B ⊆ A, (∀ x ∈ B, shifted n i (u x) = shifted n i (v x)) ∧
      (∑ x ∈ A \ B, y x) ≤ (∑ x ∈ A, y x)/n := by
  let J := fun i => A.filter (fun x => shifted n i (u x) ≠ shifted n i (v x))
  have hd (i) (hi : i<n) (j) (hj : j<n) (hne : i≠j) : Disjoint (J i) (J j) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨h,h1⟩ := mem_filter.mp hx
    exact hne (only_shift hi hj (hu _ h) (hv _ h) h1 (mem_filter.mp hx').2)
  obtain ⟨i,hi,hcost⟩ := light_class hn (fun _ _ => filter_subset _ _) hd hy
  refine ⟨i,hi,A \ J i,sdiff_subset,?_,?_⟩
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
    exact Classical.byContradiction fun he => h2 (mem_filter.mpr ⟨h1,he⟩)
  have he : A \ (A \ J i) = J i := by
    ext x
    have h : x ∈ J i → x ∈ A := fun h' => (mem_filter.mp h').1
    simp only [mem_sdiff]
    tauto
  rwa [he]


end
end R67.Parcel
