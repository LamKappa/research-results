import DD.Late.Contact
import DD.Late.Sender

namespace DD.Late
open KSum Finset Twig
noncomputable section

variable {V : Type} [DecidableEq V] {R l a b : ℝ} {i j : BTree V}
    {r z : V} {U : Finset V}

theorem swapped (R : ℝ) (i j : BTree V) (a b : ℝ) :
    gain R i a j b = gain R j b i a := by
  funext U
  by_cases x : wet U i <;> by_cases y : wet U j <;>
    simp [gain,route,x,y,max_comm]

theorem forced (unlit : labels i ⊆ U) (R : ℝ) (a b : ℝ)
    (hb : 0 ≤ b) (ht : j.Nonneg) (hj : Inner j) (sz : j.cost ≤ R)
    (lit : wet U j) (touch : ¬Disjoint (reach j (j.near-l)) U) :
    l ≤ gain R i a j b U := by
  have e : U ≠ ∅ := by intro g;rw [g] at touch;simp at touch
  have nh : ¬wet U i := not_not.mpr unlit
  have bound := station ht hj sz lit touch
  have pos := (lawful (U:=U) ((cost_nonneg ht).trans sz) ht).w0
  rw [gain,ite_eq_right e,route,ite_eq_right nh,ite_eq_left lit]
  refine le_min (le_max_of_le_right ?_) (le_max_of_le_right ?_)
  · rw [near];linarith
  · rw [pair,Port.edge_wait,near];linarith

theorem left_access (r z : V) (a : ℝ) (hb : 0 ≤ b) (ht : j.Nonneg)
    (hj : Inner j) (sz : j.cost ≤ R) (l : ℝ) :
    Supports (labels (.fork r (.tip z) a j b)) (gain R (.tip z) a j b)
      z (reach j (j.near-l)) l := by
  intro S miss touch
  by_cases wetJ : labels j ⊆ S
  · left;rw [labels_fork,labels_tip];exact union_subset (singleton_subset_iff.mpr miss) wetJ
  · right
    exact forced (by simpa using miss) R _ _ hb ht hj sz wetJ touch

theorem right_access (r z : V) (b : ℝ) (ha : 0 ≤ a) (ht : i.Nonneg)
    (hi : Inner i) (sz : i.cost ≤ R) (l : ℝ) :
    Supports (labels (.fork r i a (.tip z) b)) (gain R i a (.tip z) b)
      z (reach i (i.near-l)) l := by
  rw [swapped,labels_fork,union_comm,←labels_fork r (.tip z) i b a]
  exact left_access _ _ _ ha ht hi sz l
end
end DD.Late
