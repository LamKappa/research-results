import RP.Exchange.SplitMetric
namespace Exchange.Resolved
open Finset Chain
open scoped Classical
noncomputable section
variable {d b n : ℕ} {g : Diagram d b n} {s m : ℕ} {ε : ℝ}

def density (m d n : ℕ) := (6+d)*factor m d*(1+reachLimit m n)

structure Subcubic (ε : ℝ) (m s U : ℕ) (g : Diagram d b n) : Prop where
  order : s ≤ Fintype.card (Vtx g) ∧ Fintype.card (Vtx g) ≤ U*s
  positive : ∀ e, 0 < weight g m e
  bounded : Bounded (graph g) (weight g m) (multiplier g * reachLimit m n)
  degree_bound : ∀ v, (incident g v).card ≤ 3
  matching : ∀ u v, pair g u v → u ≠ v ∧ pair g v u ∧ ∀ w, pair g u w → v=w
  feasible : usable g (basic g)
  connected : ∀ e ∈ basic g, path g (basic g) ((graph g).ends e).1 (first (owner g) root) ∧
    path g (basic g) ((graph g).ends e).2 (first (owner g) root)
  tree : ∀ e ∈ basic g, ¬path g ((basic g).erase e) ((graph g).ends e).1 ((graph g).ends e).2
  minimal : ∀ S ⊆ basic g, usable g S → S = basic g
  optimum : ∃ P, usable g P ∧ (∀ S, usable g S → spent g m P ≤ spent g m S) ∧
    (2-ε)*(spent g m P:ℝ) < (spent g m (basic g):ℝ)
  physical : ∀ S, usable g S → spent g m S < spent g m (basic g) →
    Fintype.card (Vtx g) < U*(S \ basic g).card
  original : ∀ e ∈ basic g, distance (graph g) (weight g m) ((graph g).ends e) = weight g m e
  abstract_bound : ∀ P ⊆ basic g, ∀ L, abstractOK (graph g) P L (pair g) →
    (listCost (graph g) (weight g m) P L < spent g m (basic g) ∨
      ∃ S, realizes (graph g) P L S ∧ amount (weight g m) S < spent g m (basic g)) →
    Fintype.card (Vtx g) < U*L.card

theorem subcubic (w : Family ε m s g) : Subcubic ε m s (density m d n) g := by
  let U := (6+d)*factor m d
  have hu : 0 < U := by unfold U factor;positivity
  have he : Fintype.card (Vtx g) ≤ U*s :=
    (order_le g).trans ((Nat.mul_le_mul_left _ w.vertices.2).trans_eq (mul_assoc ..).symm)
  have hh : U ≤ density m d n := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨⟨w.vertices.1.trans (order_ge g),he.trans (Nat.mul_le_mul_right _ hh)⟩,
    weight_pos g m w.weight, metric_cap g m w.weight (by have := w.large;omega),
    degree g, (fun _ _ h => ⟨no_loop g h,symmetric g h,fun _ => unique g h⟩),
    basic_usable g,tree_touches g,?_,fun _ => minimal_split w,?_,?_,
    fun _ h => metric_old g m w.weight w.large h,?_⟩
  · intro e h
    exact fun h' => acyclic g h (larger _ (erase_subset_erase _ (basic_subset g)) h')
  · let S := univ.filter (usable g)
    have hs : S.Nonempty := ⟨_,mem_filter.mpr ⟨mem_univ _,backup_ok g⟩⟩
    obtain ⟨P,hp,hb⟩ := exists_min_image S (spent g m) hs
    have hl : ∀ Q, usable g Q → spent g m P ≤ spent g m Q := fun Q hQ =>
      hb _ (mem_filter.mpr ⟨mem_univ _,hQ⟩)
    exact ⟨P,(mem_filter.mp hp).2,hl,gap w P (hl _ (backup_ok g))⟩
  · intro S h hc
    have h₀ : (added g S).card ≤ (S \ basic g).card := by
      apply card_le_card_of_injOn (fun x => Sum.inl (Sum.inr x))
      · intro x hx
        exact mem_sdiff.mpr ⟨(mat ..).mp (new_part.mp hx),by simp [Retained,tagSet]⟩
      exact fun _ _ _ _ e => Sum.inr.inj (Sum.inl.inj e)
    exact he.trans_lt ((Nat.mul_lt_mul_of_pos_left ((escape w h hc).trans_le h₀) hu).trans_le
      (Nat.mul_le_mul_right _ hh))
  · intro P hp L hok hc
    have hs := abstract_escape w hp hok hc
    apply he.trans_lt
    apply (Nat.mul_lt_mul_of_pos_left hs hu).trans_le
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left U (Nat.le_add_left _ _))

end
end Exchange.Resolved

namespace Exchange
open Resolved
/-- One fixed choice of constants for all orders. The second graph has
positive integer costs, maximum degree three and a matching of hard pairs. -/
theorem complete (ε : ℝ) (hε : 0 < ε) :
    ∃ m d n W U : ℕ, 0 < W ∧ 0 < U ∧ ∀ s : ℕ, 0 < s →
      ∃ (b : ℕ) (g : Diagram d b n), Physical ε m s W g ∧ Metric m s W g ∧
        TrialResult m s g ∧ Subcubic ε m s U g := by
  obtain ⟨m,hm,he⟩ := parameters ε hε
  refine ⟨m,10*m,20*m-2,factor m (10*m),density m (10*m) (20*m-2),
    by unfold factor;omega,by unfold density factor; positivity,?_⟩
  intro s hs
  obtain ⟨b,g,hg⟩ := sizes (n:=20*m-2) hm he rfl (by omega) hs
  exact ⟨b,g,hg.physical,hg.metric,hg.trial_result,subcubic hg⟩
end Exchange
