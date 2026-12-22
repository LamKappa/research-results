import RP.SF167.LifeWord
namespace R67
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {h : History E}
    {i j : Mask D} {d : D}

namespace Net

def x (g : Net V E D) (P : Finset E) (h : History E) (i : Mask D) :=
  g.publicTime P h i / g.lastVisit P h i

def mentions (g : Net V E D) (P : Finset E) (h : History E) (d : D) :=
  (g.labels P h).filter (fun i => i d ≠ 0)

variable (hh : g.Progress P g.cost h)
include hh

theorem all_visits (d : D) :
    ∑ i ∈ g.mentions P h d, g.publicTime P h i = 2*g.death P h d :=
  (by_word_sum _).trans (g.cumulative hh d)

theorem named_max (hi : i ∈ g.labels P h) (hd : i d ≠ 0) :
    g.publicTime P h i ≤ 2*g.death P h d := by
  rw [←all_visits hh]
  exact single_le_sum (fun j _ => g.public_nn _ _ _) (mem_filter.mpr ⟨hi,hd⟩)

theorem death_pos (hi : i ∈ g.labels P h) (hd : i d ≠ 0) :
    0 < g.death P h d := by
  linarith only [exposure_iff.mpr hi,named_max hh hi hd]

theorem endpoint_pos (hi : i ∈ g.labels P h) :
    0 < g.lastVisit P h i := by
  obtain ⟨d,hd,he⟩ := Era.last_paid hh hi
  rw [he]
  exact death_pos hh hi hd

theorem range_x (hi : i ∈ g.labels P h) :
    0 < g.x P h i ∧ g.x P h i ≤ 2 := by
  obtain ⟨d,hd,he⟩ := Era.last_paid hh hi
  have ht := endpoint_pos hh hi
  exact ⟨div_pos (exposure_iff.mpr hi) ht,
    (div_le_iff₀ ht).mpr (by rw [he];exact named_max hh hi hd)⟩

theorem column (d : D) :
    (∑ i ∈ g.mentions P h d, g.x P h i / 2) ≤ 1 := by
  rcases (g.mentions P h d).eq_empty_or_nonempty with he|hn
  · rw [he,sum_empty];norm_num
  obtain ⟨i,hi⟩ := hn
  have ht := death_pos hh (mem_filter.mp hi).1 (mem_filter.mp hi).2
  have hs : (∑ i ∈ g.mentions P h d,g.x P h i/2) ≤
      ∑ i ∈ g.mentions P h d, g.publicTime P h i * (2*g.death P h d)⁻¹ := by
    apply sum_le_sum
    intro j hj
    have hv := div_le_div_of_nonneg_left (g.public_nn P h j) ht
      (after_user (g:=g) (P:=P) (h:=h) (mem_filter.mp hj).2)
    refine (div_le_div_of_nonneg_right hv (by norm_num : (0:ℚ)≤2)).trans_eq ?_
    ring
  rw [←sum_mul,all_visits hh,mul_inv_cancel₀ (mul_pos (by norm_num) ht).ne'] at hs
  exact hs

theorem exclusive (hi : i ∈ g.labels P h) (hj : j ∈ g.labels P h)
    (h₁ : 1 < g.x P h i) (h₂ : 1 < g.x P h j)
    (hd : i d ≠ 0) (he : j d ≠ 0) : i=j := by
  by_contra hn
  have hsub : {i,j} ⊆ g.mentions P h d :=
    insert_subset (mem_filter.mpr ⟨hi,hd⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hj,he⟩))
  have hs := (sum_le_sum_of_subset_of_nonneg (f:=fun i => g.x P h i/2)
    hsub (fun _ hk _ => half_pos (range_x hh (mem_filter.mp hk).1).1 |>.le)).trans
    (column hh d)
  rw [sum_pair hn] at hs
  linarith only [h₁,h₂,hs]

end Net
end
end R67
