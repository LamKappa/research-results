import RP.SF167.BadgeBase
namespace R67.Badge
open Finset R67
open Tickets (frac)
variable {V E D : Type} [Fintype D] [DecidableEq D]
  [Fintype V] [DecidableEq V] [DecidableEq E]
  {g : Net V E D} {P : Finset E} {h : History E}
  {i j : Mask D} {d n : ℕ}

def omitted (g : Net V E D) (P : Finset E) (h : History E) (d : ℕ) :=
  (g.labels P h).filter fun i => cap d < (lower g P h d i).card

omit [DecidableEq D] in
theorem discover (hi : i ∈ g.labels P h) (hx : g.x P h i ≤ 1)
    (ho : i ∉ omitted g P h d)
    (hj : j ∈ displayed g P h d) (hs : part j i) :
    j ∈ wanted g P h d i := by
  have hc : (lower g P h d i).card ≤ cap d :=
    le_of_not_gt fun h' => ho (mem_filter.mpr ⟨hi,h'⟩)
  rw [wanted,ite_eq_left ⟨hx,hc⟩]
  exact mem_insert_of_mem (mem_filter.mpr ⟨hj,hs⟩)

variable (hh : g.Progress P g.cost h)
include hh
omit [DecidableEq D] in
theorem exposure_le (hd : 0<d) (hj : j ∈ displayed g P h d) :
    g.lastVisit P h j ≤ d*g.publicTime P h j := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hj
  have ht := Net.endpoint_pos hh h1
  rw [Net.x,frac,div_le_div_iff₀ (by positivity) ht] at h2
  simpa only [one_mul,mul_comm] using h2

omit [DecidableEq D] in
theorem used_sub (hd : 0<d) (hj : j ∈ displayed g P h d) :
    (∑ i ∈ (g.labels P h).filter (part j), g.publicTime P h i)
      ≤ 2*d*g.publicTime P h j := by
  obtain ⟨a,ha⟩ := Net.activeD_nonempty hh (mem_filter.mp hj).1
  have ha' := (mem_filter.mp ha).2
  have hs : (g.labels P h).filter (part j) ⊆ g.mentions P h a := by
    intro i hi
    obtain ⟨h0,hr⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨h0,hr _ ha'⟩
  apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => g.public_nn ..)).trans
  rw [Net.all_visits hh,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((Net.after_user ha').trans (exposure_le hh hd hj)) (by norm_num)

omit [DecidableEq D] in
theorem weight_total (hd : 0<d) :
    (∑ i ∈ g.labels P h, ((lower g P h d i).card:ℚ)*g.publicTime P h i)
        ≤ 2*d*g.volume h P := by
  have h1 : ∀ i : Mask D, ((lower g P h d i).card:ℚ)*g.publicTime P h i =
      ∑ j ∈ displayed g P h d, if part j i then g.publicTime P h i else 0 := by
    intro i
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  simp_rw [h1]
  rw [sum_comm]
  have he : ∀ j : Mask D,
      (∑ i ∈ g.labels P h, if part j i then g.publicTime P h i else 0) =
      ∑ i ∈ (g.labels P h).filter (part j),g.publicTime P h i := by
    intro j;rw [sum_filter]
  simp_rw [he]
  refine (sum_le_sum (fun j hj => used_sub hh hd hj)).trans ?_
  rw [←mul_sum,←Net.labels_sum hh]
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => g.public_nn ..))
    (by positivity)

omit [DecidableEq D] in
theorem excess (hd : 0<d) :
    (∑ i ∈ omitted g P h d,g.publicTime P h i) ≤ g.volume h P / d := by
  have he :
      (cap d:ℚ)*(∑ i ∈ omitted g P h d,g.publicTime P h i) ≤ 2*d*g.volume h P := by
    apply le_trans _ (weight_total hh hd)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show omitted g P h d ⊆ g.labels P h from filter_subset ..)
      (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (g.public_nn ..)))
    rw [mul_sum]
    exact sum_le_sum fun _ hi =>
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_filter.mp hi).2.le) (g.public_nn ..)
  unfold cap at he
  push_cast at he
  rw [le_div_iff₀ (by positivity : (0:ℚ)<d)]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ)<2*d)
  linarith only [he]

end R67.Badge
