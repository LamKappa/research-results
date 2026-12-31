import RP.SF167.Settlement
/-! Choose a demand coordinate of maximum total exposure in each competing
word. A word can win the direct refund only with strictly more than half
of every incident coordinate's exposure. Two winners cannot overlap. -/
namespace R67
noncomputable section
open Finset Module Submodule
open scoped Classical

variable {D R : Type} [Fintype D]
def timeOn (A : Finset R) (w : R → Mask D) (y : R → ℚ) (d : D) :=
  ∑ i ∈ A.filter (fun i => w i d ≠ 0), y i

theorem best_key [Nonempty D] (A : Finset R) (w : R → Mask D) (y : R → ℚ) :
    ∃ key : Mask D → D, ∀ j : Mask D, j ≠ 0 →
      j (key j) ≠ 0 ∧ ∀ d, j d ≠ 0 → timeOn A w y d ≤ timeOn A w y (key j) := by
  have ex : ∀ j : Mask D, ∃ x, j ≠ 0 → j x ≠ 0 ∧
      ∀ d, j d ≠ 0 → timeOn A w y d ≤ timeOn A w y x := by
    intro j
    by_cases hj : j = 0
    · exact ⟨Classical.arbitrary _,by simp [hj]⟩
    have hn : (univ.filter fun d => j d ≠ 0).Nonempty := by
      by_contra h
      apply hj
      funext d
      by_contra hd
      exact h ⟨d,mem_filter.mpr ⟨mem_univ _,hd⟩⟩
    obtain ⟨x,hx,hm⟩ := exists_max_image _ (timeOn A w y) hn
    exact ⟨x,fun _ => ⟨(mem_filter.mp hx).2,fun d hd => hm d
      (mem_filter.mpr ⟨mem_univ d,hd⟩)⟩⟩
  exact Classical.axiomOfChoice (r:=fun (j : Mask D) (x : D) => j ≠ 0 → j x ≠ 0 ∧
    ∀ d, j d ≠ 0 → timeOn A w y d ≤ timeOn A w y x) ex

theorem winning_fraction {A T : Finset R} {w : R → Mask D} {y m : R → ℚ}
    {key : Mask D → D} {K : Mask D → Finset R} {L : Finset (Mask D)} {j : Mask D}
    (ht : T ⊆ A) (hy : ∀ i ∈ A, 0 ≤ y i) (hm : ∀ i ∈ T, 0 ≤ m i)
    (hk : ∀ j, K j ⊆ fiber A w j) (hn : ∀ j, (K j).Nonempty → j (key j) ≠ 0)
    (hj : j ∈ reserveSet A T w y m key K L) :
    timeOn A w y (key j) < 2*(∑ i ∈ fiber A w j, y i) := by
  have hq := reserve_pos ht hy hm hj
  have h1 := (mem_filter.mp hj).2
  have hg : 0 ≤ gross T w y m j :=
    div_nonneg (sum_nonneg (fun _ hi => mul_nonneg (hm _ (mem_filter.mp hi).1)
      (hy _ (ht (mem_filter.mp hi).1)))) (by norm_num)
  have h0 := sum_le_sum_of_subset_of_nonneg (f:=y) (hk j)
    (fun _ hi _ => hy _ (mem_filter.mp hi).1)
  unfold timeOn
  rw [← fiber_off A w y key (hn j hq)]
  linarith only [h0,h1,hg]

theorem two_winners {A T : Finset R} {w : R → Mask D} {y m : R → ℚ}
    {key : Mask D → D} {K : Mask D → Finset R} {L : Finset (Mask D)} {i j : Mask D}
    (ht : T ⊆ A) (hy : ∀ i ∈ A, 0 ≤ y i) (hm : ∀ i ∈ T, 0 ≤ m i)
    (hk : ∀ j, K j ⊆ fiber A w j) (hn : ∀ j, (K j).Nonempty → j (key j) ≠ 0)
    (highest : ∀ j, (K j).Nonempty → ∀ d, j d ≠ 0 →
      timeOn A w y d ≤ timeOn A w y (key j))
    (hi : i ∈ reserveSet A T w y m key K L)
    (hj : j ∈ reserveSet A T w y m key K L) (hne : i ≠ j) : i (key j) = 0 := by
  classical
  by_contra hd
  have h1 := winning_fraction ht hy hm hk hn hi
  have h2 := winning_fraction ht hy hm hk hn hj
  have h3 := highest i (reserve_pos ht hy hm hi) (key j) hd
  have h4 := hn j (reserve_pos ht hy hm hj)
  have hsub : fiber A w i ∪ fiber A w j ⊆ A.filter (fun r => w r (key j) ≠ 0) := by
    intro r hr
    rcases mem_union.mp hr with hx|hx
    · obtain ⟨h0,hx'⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨h0,by rw [hx']; exact hd⟩
    · obtain ⟨h0,hx'⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨h0,by rw [hx']; exact h4⟩
  have hdis : Disjoint (fiber A w i) (fiber A w j) :=
    disjoint_left.mpr fun _ ha hb => hne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
  have h0 := sum_le_sum_of_subset_of_nonneg (f:=y) hsub
    (fun _ h _ => hy _ (mem_filter.mp h).1)
  rw [sum_union hdis] at h0
  unfold timeOn at h1 h2 h3
  linarith only [h0,h1,h2,h3]
end
end R67
