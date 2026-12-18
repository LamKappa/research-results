import RP.SF85.LeafSchedule
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {H P Q J : Finset E} {l : V → Bit} {u v : V} {σ : Mask D}

open ForestDP
namespace Anchored
variable {z : V → V} {c : ℚ}


theorem interaction_nn (hp : ∀ x, 0 ≤ p x) (F : Finset E) (i : E) (v w : V) :
    0 ≤ interaction g F p i v w := by
  unfold interaction penalty
  split
  · exact g.nn _
  split
  · exact add_nonneg zero_le_one (sum_nonneg (fun _ _ => hp _))
  exact le_rfl

theorem admissible_opt (hf : g.forest F) (hp : ∀ v, 0 ≤ p v)
    (hz : optimal (inputs g F S p) univ F (fee S p) z) :
    consistent g F z := by
  obtain ⟨w,hw,ht⟩ := comparison g hf hp S (empty_subset _)
  have hc := (hz.2 w hw).trans ht
  have h1 : value g ∅ S p ≤ ∑ v, p v := by
    rw [value,g.bill_empty,zero_add,g.rent_empty _ (value_nn g hp _ S)]
    apply sum_le_sum
    intro v _
    unfold outsideValue
    split
    · exact hp _
    exact le_rfl
  intro i hi ho
  by_contra h
  have he : ForestDP.pair (inputs g F S p) z i = penalty p := by
    simp only [ForestDP.pair,inputs,interaction,ite_eq_right h,ite_eq_left ho]
  have h2 : penalty p ≤ ∑ j ∈ F, ForestDP.pair (inputs g F S p) z j :=
    he.symm.trans_le (single_le_sum (f:=ForestDP.pair (inputs g F S p) z)
      (fun _ _ => interaction_nn g hp _ _ _ _) hi)
  have h3 : 0 ≤ ∑ v, fee S p v (z v) := sum_nonneg (fun _ _ => by
    unfold fee share; split_ifs <;> first | exact le_rfl | exact hp _)
  unfold energy at hc
  unfold penalty at h2
  linarith only [hc,h1,h2,h3]

structure Minimum (F : Finset E) (S : Finset V) (p : V → ℚ) (Q : Finset E) : Prop where
  sub : Q ⊆ F
  lower : ∀ T ⊆ F, value g Q S p ≤ value g T S p

theorem optimal_projection (hf : g.forest F) (hp : ∀ v, 0 ≤ p v)
    (hz : optimal (inputs g F S p) univ F (fee S p) z) :
    Minimum g F S p (kept g F z) := by
  refine ⟨filter_subset _ _,?_⟩
  intro T ht
  obtain ⟨w,hw,hc⟩ := comparison g hf hp S ht
  exact (realised g hf hp (admissible_opt g hf hp hz) hz.1).trans ((hz.2 _ hw).trans hc)

def prune (F : Finset E) (S : Finset V) (p : V → ℚ) :=
  kept g F (ForestDP.solve (inputs g F S p)
    (schedule g.ends F.card F.toList) (fee S p))

theorem schedule_ready (hf : g.forest F) (S : Finset V) (p : V → ℚ) :
    Order (inputs g F S p) univ F (schedule g.ends F.card F.toList) := by
  have h := scheduled (g:=g) (a:=inputs g F S p) (es:=F.toList) (A:=univ) rfl F.card
    (by simp) (by simpa) (subset_univ _)
  rwa [toList_toFinset] at h

theorem prune_opt (hf : g.forest F) (hp : ∀ v, 0 ≤ p v) (S : Finset V) :
    Minimum g F S p (prune g F S p) :=
  optimal_projection g hf hp (solve_correct (valid g _ _ _) (schedule_ready g hf _ _) _)

theorem ordinary_score (F : Finset E) (p : V → ℚ) :
    value g F ∅ p = g.score F p := by
  have he : outsideValue g F ∅ p = p := by ext;simp [outsideValue,connectedTo]
  rw [value,he,score]

theorem prune_stable (hf : g.forest F) (hp : ∀ v, 0 ≤ p v) :
    let T := prune g F ∅ p
    T ⊆ F ∧ g.Stable T p ∧ g.score T p ≤ g.score F p := by
  have hz := prune_opt g hf hp ∅
  have hh (H) (hH : H ⊆ F) := hz.lower _ hH
  simp only [ordinary_score] at hh
  exact ⟨hz.sub,⟨g.forest_sub hf hz.sub,hp,fun _ ht => hh _ (ht.trans hz.sub)⟩,
    hh _ (Subset.refl _)⟩
end Anchored

end
end R85.Net

