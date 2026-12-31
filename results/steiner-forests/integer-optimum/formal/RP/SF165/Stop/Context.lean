import RP.SF165.Stop.Rent

/-! Analysis-only incremental cost, uniform in every prior real
context. The old IDs are never withdrawn. Extra physical coincidences
can only improve an upper bound. -/

namespace R65.Stop.NetCost
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N H F R T Z : Finset E} {A S B M X Y U : Finset V}
    {x y v : V} {p q : V → ℚ} {a b t : ℚ}

def Allows (g : Net V E D) (N : Finset E) (p : V → ℚ) (M S : Finset V) (a : ℚ) :=
  ∀ H X, M ⊆ X → ∃ R ⊆ N, g.bill R + rent g (H ∪ R) (X ∪ S) p ≤ a + rent g H X p

theorem Allows.weaken (h : Allows g N p M S a) (hab : a ≤ b) : Allows g N p M S b := by
  intro H X hm
  obtain ⟨R,hr,hh⟩ := h H X hm
  exact ⟨R,hr,hh.trans (add_le_add hab le_rfl)⟩

theorem Allows.after (h : Allows g N p M S a) (h' : Allows g N p B U b)
    (hm : B ⊆ M ∪ S) :
    Allows g N p M (S ∪ U) (a+b) := by
  intro H X hx
  obtain ⟨R,hr,hb⟩ := h H X hx
  obtain ⟨T,ht,hc⟩ := h' (H ∪ R) (X ∪ S)
    (hm.trans (union_subset_union hx (Subset.refl _)))
  refine ⟨R ∪ T,union_subset hr ht,?_⟩
  rw [← union_assoc,← union_assoc]
  linarith only [g.union_le R T,hb,hc]

theorem Allows.less (hp : ∀ v, 0 ≤ p v) (h : Allows g N p M S a) (hb : B ⊆ M ∪ S) :
    Allows g N p M B a := by
  intro H X hx
  obtain ⟨R,hr,hh⟩ := h H X hx
  have hu : X ∪ B ⊆ X ∪ S :=
    union_subset subset_union_left (hb.trans (union_subset_union hx (Subset.refl _)))
  exact ⟨R,hr,(add_le_add le_rfl (mono hp hu _ _)).trans hh⟩

theorem Allows.family {J : Type}
    (W : Finset J) (C : J → Finset V) (f : J → ℚ)
    (h : ∀ j ∈ W, Allows g N p M (C j) (f j)) :
    Allows g N p M (W.biUnion C) (∑ j ∈ W, f j) := by
  induction W using Finset.induction_on with
  | empty =>
    intro H X _
    exact ⟨∅,empty_subset _,by simp⟩
  | @insert j W hj ih =>
    rw [biUnion_insert,sum_insert hj]
    exact (h _ (mem_insert_self _ _)).after
      (ih (fun _ hv => h _ (mem_insert_of_mem hv))) subset_union_left

theorem singletons (g : Net V E D) (N : Finset E) (hp : ∀ v, 0 ≤ p v) (M S : Finset V) :
    Allows g N p M S (∑ v ∈ S \ M, p v) := by
  intro H X hm
  refine ⟨∅,empty_subset _,?_⟩
  rw [g.bill_empty,union_empty,zero_add,add_comm]
  exact (add_names hp g H X S).trans
    (add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff (Subset.refl _) hm)
      (fun _ _ _ => hp _)))

variable [Fintype E]

/-- These finite extrema concern the hidden comparison. No instruction
of the actual algorithm computes them. -/
def increment (g : Net V E D) (N : Finset E) (p : V → ℚ) (M S : Finset V) :=
  let C := (univ : Finset (Finset E × Finset V))
  let f (u : Finset E × Finset V) (R : Finset E) :=
    g.bill R + rent g (u.1 ∪ R) (u.2 ∪ M ∪ S) p - rent g u.1 (u.2 ∪ M) p
  (C.image fun u => (N.powerset.image (f u)).min' ((powerset_nonempty N).image _)).max'
    (univ_nonempty.image _)

theorem increment_le (h : Allows g N p M S a) : increment g N p M S ≤ a := by
  unfold increment
  dsimp only
  apply max'_le
  intro z hz
  obtain ⟨⟨H,X⟩,_,rfl⟩ := mem_image.mp hz
  obtain ⟨R,hr,hh⟩ := h H (X ∪ M) subset_union_right
  exact (min'_le _ _ (mem_image_of_mem _ (mem_powerset.mpr hr))).trans
    (sub_le_iff_le_add.mpr hh)

theorem accomplished (g : Net V E D) (N : Finset E) (p : V → ℚ) (M S : Finset V) :
    Allows g N p M S (increment g N p M S) := by
  intro H X hm
  let f (u : Finset E × Finset V) (R : Finset E) :=
    g.bill R + rent g (u.1 ∪ R) (u.2 ∪ M ∪ S) p - rent g u.1 (u.2 ∪ M) p
  let price (u) := (N.powerset.image (f u)).min' ((powerset_nonempty N).image _)
  have hlow : price (H,X) ∈ N.powerset.image (f (H,X)) := min'_mem ..
  obtain ⟨R,hr,he⟩ := mem_image.mp hlow
  have he' : f (H,X) R ≤ increment g N p M S :=
    he.trans_le (le_max' _ _ (mem_image_of_mem price (mem_univ _)))
  dsimp only [f] at he'
  rw [union_eq_left.mpr hm] at he'
  exact ⟨R,mem_powerset.mp hr,sub_le_iff_le_add.mp he'⟩

end
end R65.Stop.NetCost
