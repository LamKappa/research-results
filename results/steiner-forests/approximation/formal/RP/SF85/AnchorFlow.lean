import RP.SF85.AnchorEnergy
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


omit [Fintype V] in
theorem must_keep (hc : consistent g F z) (hx : g.walk (kept g F z) x v)
    (h1 : i ∈ g.path F x (z x)) (hv : g.edgeEnd i v) : i ∈ kept g F z := by
  have he := g.path_sub _ _ _ h1
  rcases mem_union.mp (g.path_triangle F x v (z x) h1) with h|h
  · exact g.path_min hx (filter_subset _ _) h
  have hz := kept_same g hx
  rw [hz] at h
  apply mem_filter.mpr
  refine ⟨he,hc _ he ?_⟩
  rcases hv with rfl|rfl
  · exact .inl h
  exact .inr h

theorem reaches_root (hf : g.forest F) (hc : consistent g F z)
    (hw : g.walk F x (z x)) : g.walk (kept g F z) x (z x) := by
  let B := g.block (kept g F z) x
  have hl : g.closed (g.path F x (z x)) (tag B) := by
    intro i hi
    apply tagged.mpr
    constructor
    · intro hx
      have he := must_keep g hc (g.walk_symm (g.in_block.mp hx)) hi (Or.inl rfl)
      exact g.in_block.mpr (g.walk_trans (g.walk_symm (g.walk_edge he)) (g.in_block.mp hx))
    intro hx
    have he := must_keep g hc (g.walk_symm (g.in_block.mp hx)) hi (Or.inr rfl)
    exact g.in_block.mpr (g.walk_trans (g.walk_edge he) (g.in_block.mp hx))
  exact g.walk_symm (g.in_block.mp ((tagged.mp (g.walk_const (g.path_walk hf hw) hl)).mp
    (g.block_self _ x)))

omit [Fintype V] in
theorem fee_nn (hp : ∀ x, 0 ≤ p x) (S : Finset V) (v w : V) :
    0 ≤ fee S p v w := by
  unfold fee share
  split_ifs <;> first | exact le_rfl | exact hp _

theorem outside_le (hf : g.forest F) (hp : ∀ x, 0 ≤ p x) (hc : consistent g F z)
    (ha : admissible (inputs g F S p) univ z) :
    g.rent (kept g F z) (outsideValue g (kept g F z) S p) ≤ ∑ v, fee S p v (z v) := by
  have h1 (v) := (allowed g _ _ _ v _).mp (ha v (mem_univ _))
  have h2 (v) := reaches_root g hf hc (h1 v).1
  have h3 (v) : z (z v)=z v := (kept_same g (h2 v)).symm
  obtain ⟨B,hb,he⟩ := g.rent_selected _ (value_nn g hp (kept g F z) S)
  have hinj : Set.InjOn z (↑B : Set V) := by
    intro v hv u hu he
    have h := h2 v
    rw [he] at h
    exact hb _ hv _ hu (g.walk_trans h (g.walk_symm (h2 u)))
  rw [he]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (B.image z))
    (fun _ _ _ => fee_nn hp _ _ _))
  rw [sum_image hinj]
  apply sum_le_sum
  intro v _
  by_cases h : g.connectedTo (kept g F z) S v
  · rw [outsideValue,ite_eq_left h]; exact fee_nn hp _ _ _
  have hn : z v ∉ S := fun he' => h ⟨_,he',h2 _⟩
  rw [outsideValue,ite_eq_right h,h3,fee,ite_eq_left rfl,share,ite_eq_right hn]
  exact (h1 _).2.resolve_left hn

theorem realised (hf : g.forest F) (hp : ∀ x, 0 ≤ p x) (hc : consistent g F z)
    (ha : admissible (inputs g F S p) univ z) :
    value g (kept g F z) S p ≤ labelling g F S p z := by
  have he : (∑ i ∈ F, ForestDP.pair (inputs g F S p) z i) = g.bill (kept g F z) := by
    rw [bill,kept,sum_filter]
    apply sum_congr rfl
    intro i hi
    simp only [ForestDP.pair,inputs,interaction]
    split
    · rfl
    next hn => exact ite_eq_right (mt (hc _ hi) hn)
  unfold value labelling energy
  rw [he,add_comm]
  exact add_le_add (outside_le g hf hp hc ha) le_rfl

end Anchored

end
end R85.Net

