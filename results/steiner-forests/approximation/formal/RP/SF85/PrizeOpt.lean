import RP.SF85.CollectPrize
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

open ForestDP Anchored
namespace Collection
variable {z : V → V} {c : ℚ}

structure Best (F : Finset E) (a : V) (p : V → ℚ) (H : Finset E) : Prop where
  sub : H ⊆ F
  le : ∀ T ⊆ F, objective g H a p ≤ objective g T a p

theorem consistent_opt (hf : g.forest F) (hp : ∀ v, 0 ≤ p v)
    (hz : optimal (inputs g F {a} p) univ F (unpaid a p) z) :
    consistent g F z := by
  obtain ⟨w,hw,ht⟩ := upper g hf hp a (empty_subset _)
  have hc := (hz.2 w hw).trans ht
  have h1 : objective g ∅ a p ≤ ∑ v, p v := by
    rw [objective,g.bill_empty,zero_add]
    apply sum_le_sum
    intro v _
    split
    · exact hp _
    exact le_rfl
  intro i hi ho
  by_contra h
  have he : ForestDP.pair (inputs g F {a} p) z i = penalty p := by
    simp only [ForestDP.pair,inputs,interaction,ite_eq_right h,ite_eq_left ho]
  have h2 : penalty p ≤ ∑ j ∈ F, ForestDP.pair (inputs g F {a} p) z j :=
    he.symm.trans_le (single_le_sum (f:=ForestDP.pair (inputs g F {a} p) z)
      (fun _ _ => interaction_nn g hp _ _ _ _) hi)
  have h3 : 0 ≤ ∑ v, unpaid a p v (z v) := sum_nonneg (fun _ _ => by
    unfold unpaid; split <;> first | exact le_rfl | exact hp _)
  unfold energy at hc
  unfold penalty at h2
  linarith only [hc,h1,h2,h3]

theorem optimal_solution (hf : g.forest F) (hp : ∀ v, 0 ≤ p v)
    (hz : optimal (inputs g F {a} p) univ F (unpaid a p) z) :
    Best g F a p (kept g F z) := by
  refine ⟨filter_subset _ _,?_⟩
  intro T ht
  obtain ⟨w,hw,hc⟩ := upper g hf hp a ht
  exact (lower g hf hp (consistent_opt g hf hp hz) hz.1).trans ((hz.2 _ hw).trans hc)

def netCost (H : Finset E) (a : V) (p : V → ℚ) :=
  g.bill H - ∑ v ∈ g.block H a, p v

omit [DecidableEq V] in
theorem adjust (H : Finset E) (a : V) (p : V → ℚ) :
    objective g H a p = netCost g H a p + ∑ v, p v := by
  have h : ∑ v, (if g.walk H v a then 0 else p v) + ∑ v ∈ g.block H a, p v = ∑ v, p v := by
    rw [show g.block H a = univ.filter (fun v => g.walk H v a) by
      ext; simp only [mem_filter,mem_univ,true_and,g.in_block],sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> simp
  unfold objective netCost
  linarith only [h]

omit [DecidableEq V] in
theorem compare (h : Best g F a p H) (ht : T ⊆ F) : netCost g H a p ≤ netCost g T a p := by
  have he := h.le _ ht
  rw [adjust,adjust] at he
  exact le_of_add_le_add_right he
end Collection
end
end R85.Net

