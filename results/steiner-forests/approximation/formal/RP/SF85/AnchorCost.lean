import RP.SF85.AnchorFlow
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


theorem cheap_labels (hp : ∀ x, 0 ≤ p x) (S : Finset V) (T : Finset E) :
    ∃ z : V → V, (∀ x, g.walk T x (z x)) ∧
    (∀ x y, g.walk T x y → z x=z y) ∧
    (∀ x, z x ∈ S ∨ p x ≤ p (z x)) ∧
    (∀ x, g.connectedTo T S x → z x ∈ S) := by
  let f := fun (U : Finset V) (x : V) =>
    x ∈ U ∧ ((U ∩ S).Nonempty → x ∈ S) ∧ (x ∈ S ∨ p x=peak p U)
  have hx (U) (hu : U ∈ g.parts T) : ∃ x, f U x := by
    by_cases he : (U ∩ S).Nonempty
    · obtain ⟨x,hx⟩ := he
      exact ⟨x,(mem_inter.mp hx).1,fun _ => (mem_inter.mp hx).2,.inl (mem_inter.mp hx).2⟩
    obtain ⟨x,hx,hh⟩ := peak_owner hp (g.nonempty_part hu)
    exact ⟨x,hx,fun h => (he h).elim,.inr hh⟩
  let z (x : V) := (hx (g.block T x) (g.mem_parts T x)).choose
  have he (x) : f (g.block T x) (z x) := (hx _ (g.mem_parts T x)).choose_spec
  refine ⟨z,fun x => g.walk_symm (g.in_block.mp (he x).1),?_,?_,?_⟩
  · intro x y hw
    let pick := fun U (h : U ∈ g.parts T) => (hx _ h).choose
    change pick (g.block T x) (g.mem_parts T x) = pick (g.block T y) (g.mem_parts T y)
    congr 1
    exact g.block_eq.mpr hw
    exact g.mem_parts _ _
  · intro x
    exact (he x).2.2.imp_right (fun h => (le_peak p (g.block_self T x)).trans_eq h.symm)
  intro x hw
  obtain ⟨v,hv,h1⟩ := hw
  exact (he x).2.1 ⟨_,mem_inter.mpr ⟨g.in_block.mpr (g.walk_symm h1),hv⟩⟩

theorem comparison (hf : g.forest F) (hp : ∀ x, 0 ≤ p x) (S : Finset V) (ht : T ⊆ F) :
    ∃ z, admissible (inputs g F S p) univ z ∧ labelling g F S p z ≤ value g T S p := by
  obtain ⟨z,h1,h2,h3,h4⟩ := cheap_labels g hp S T
  have h5 : admissible (inputs g F S p) univ z :=
    fun x _ => (allowed _ _ _ _ _ _).mpr ⟨g.lift_walk (h1 _) ht,h3 x⟩
  have h6 (i) (hi : i ∈ F) (hn : i ∉ T) :
      z (g.ends i).1 ≠ z (g.ends i).2 := by
    intro he
    have hh := h1 (g.ends i).1
    rw [he] at hh
    have hs : T ⊆ F.erase i := fun _ h => mem_erase.mpr ⟨fun eq => hn (eq ▸ h),ht h⟩
    exact hf i hi (g.lift_walk (g.walk_trans hh (g.walk_symm (h1 _))) hs)
  have eq : (∑ i ∈ F, ForestDP.pair (inputs g F S p) z i) = g.bill T := by
    rw [bill]
    have he : ∑ i ∈ T, ForestDP.pair (inputs g F S p) z i = ∑ i ∈ T, g.cost i := by
      apply sum_congr rfl
      intro i hi
      exact ite_eq_left (h2 _ _ (g.walk_edge hi))
    rw [← he]
    symm
    apply sum_subset ht
    intro i hi hn
    have hx (v) : i ∉ g.path F v (z v) := fun h => hn (g.path_min (h1 v) ht h)
    simp only [ForestDP.pair,inputs,interaction,ite_eq_right (h6 i hi hn)]
    exact ite_eq_right (fun h => h.elim (hx _) (hx _))
  let A := univ.filter (fun x => x=z x)
  have hi : g.independent T A := by
    intro v hv x hx hw
    exact (mem_filter.mp hv).2.trans ((h2 v x hw).trans (mem_filter.mp hx).2.symm)
  have hb : (∑ v, fee S p v (z v)) ≤ g.rent T (outsideValue g T S p) := by
    unfold fee
    rw [← sum_filter]
    refine le_trans ?_ (g.rent_caps _ hi)
    apply sum_le_sum
    intro v hv
    by_cases h : g.connectedTo T S v
    · have hx : v ∈ S := (mem_filter.mp hv).2.symm ▸ h4 v h
      simp [outsideValue,share,h,hx]
    rw [outsideValue,ite_eq_right h,share]
    split
    · exact hp v
    exact le_rfl
  exact ⟨z,h5,by unfold labelling energy value; rw [eq,add_comm]; exact add_le_add le_rfl hb⟩
end Anchored

end
end R85.Net

