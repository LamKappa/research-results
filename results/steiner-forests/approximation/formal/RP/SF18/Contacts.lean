import RP.SF18.Factors
import RP.SF18.Levels
/-! §8.1. Each double-crossing record names two live, distinct-color
classes. Record times can split a class. A high-price layer must recompute
its own two-mark set. -/
namespace RSF
open Finset Module Submodule
noncomputable section
open scoped Classical

variable {I K R M : Type} [DecidableEq I] [DecidableEq K]
  [AddCommGroup M] [Module Bit M] [FiniteDimensional Bit M]

structure Contacts (v : I → M) (col : I → K) (A : Finset I) (D : Finset R)
    (lo hi : R → I) (M₁ : Finset I) (τ : I → ℚ) extends Factors v col A where
  unique : Set.InjOn col M₁
  ends : ∀ j ∈ D, lo j ∈ A ∧ hi j ∈ A
  distinct : ∀ j ∈ D, col (lo j) ≠ col (hi j)
  marker : ∀ j ∈ D, lo j ∈ M₁ ∨ hi j ∈ M₁
  timing : ∀ j ∈ D, ∀ i k, (i=lo j ∧ k=hi j ∨ i=hi j ∧ k=lo j) →
    i ∈ M₁ → k ∉ M₁ → ∀ l ∈ M₁, col k = col l → τ i < τ l

namespace Contacts
variable {v : I → M} {col : I → K} {A M₁ : Finset I} {D T : Finset R}
    {lo hi : R → I} {τ : I → ℚ} (h : Contacts v col A D lo hi M₁ τ)

def nodes (T : Finset R) (lo hi : R → I) := T.image lo ∪ T.image hi
def double (T : Finset R) (lo hi : R → I) (M₁ : Finset I) :=
  T.filter (fun j => lo j ∈ M₁ ∧ hi j ∈ M₁)
def pairSum (v : I → M) (lo hi : R → I) (r : R) := v (lo r)+v (hi r)

theorem at_left (lo hi : R → I) {j} (hj : j ∈ T) :
    lo j ∈ nodes T lo hi := mem_union_left _ (mem_image.mpr ⟨j,hj,rfl⟩)
theorem at_right (lo hi : R → I) {j} (hj : j ∈ T) :
    hi j ∈ nodes T lo hi := mem_union_right _ (mem_image.mpr ⟨j,hj,rfl⟩)
theorem member {i} (h : i ∈ nodes T lo hi) : ∃ j ∈ T, i=lo j ∨ i=hi j := by
  rcases mem_union.mp h with h'|h'
  · obtain ⟨j,hj,he⟩ := mem_image.mp h'
    exact ⟨_,hj,.inl he.symm⟩
  · obtain ⟨j,hj,he⟩ := mem_image.mp h'
    exact ⟨_,hj,.inr he.symm⟩

theorem neighbor {i} (hf : i ∈ nodes T lo hi) :
    ∃ k ∈ nodes T lo hi, ∃ j ∈ T, (i=lo j ∧ k=hi j ∨ i=hi j ∧ k=lo j) := by
  obtain ⟨j,hj,hj'⟩ := member hf
  rcases hj' with e|e
  · exact ⟨_,at_right _ _ hj,_,hj,.inl ⟨e,rfl⟩⟩
  · exact ⟨_,at_left _ _ hj,_,hj,.inr ⟨e,rfl⟩⟩

theorem double_mark :
    nodes (double T lo hi M₁) lo hi ⊆ nodes T lo hi ∩ M₁ := by
  intro i h'
  obtain ⟨j,hj,hj'⟩ := member h'
  obtain ⟨h0,h1,h2⟩ := mem_filter.mp hj
  rcases hj' with rfl|rfl
  · exact mem_inter.mpr ⟨at_left _ _ h0,h1⟩
  · exact mem_inter.mpr ⟨at_right _ _ h0,h2⟩

theorem partners (T : Finset R) (lo hi : R → I) (M₁ : Finset I) :
    ∃ n : I → I, ∀ i ∈ nodes T lo hi, n i ∈ nodes T lo hi ∧
      (i ∈ nodes (double T lo hi M₁) lo hi → n i ∈ nodes (double T lo hi M₁) lo hi) ∧
      ∃ j ∈ T, i=lo j ∧ n i=hi j ∨ i=hi j ∧ n i=lo j := by
  refine Classical.axiomOfChoice (β := fun _ : I => I)
    (r := fun i k => i ∈ nodes T lo hi → k ∈ nodes T lo hi ∧
      (i ∈ nodes (double T lo hi M₁) lo hi → k ∈ nodes (double T lo hi M₁) lo hi) ∧
      ∃ j ∈ T, i=lo j ∧ k=hi j ∨ i=hi j ∧ k=lo j) ?_
  intro i
  by_cases ha : i ∈ nodes T lo hi
  · by_cases hb : i ∈ nodes (double T lo hi M₁) lo hi
    · obtain ⟨k,hk,j,hj,hc⟩ := neighbor hb
      exact ⟨k,fun _ => ⟨(mem_inter.mp (double_mark hk)).1,fun _ => hk,j,(mem_filter.mp hj).1,hc⟩⟩
    · obtain ⟨k,hk,j,hj,hc⟩ := neighbor ha
      exact ⟨k,fun _ => ⟨hk,fun h' => (hb h').elim,j,hj,hc⟩⟩
  · exact ⟨i,fun hi' => (ha hi').elim⟩

include h

omit [FiniteDimensional Bit M] in
theorem node_subset (ht : T ⊆ D) : nodes T lo hi ⊆ A := by
  intro i ha
  obtain ⟨j,hj,hj'⟩ := member ha
  obtain ⟨h1,h2⟩ := h.ends _ (ht hj)
  rcases hj' with rfl|rfl <;> assumption


theorem count (ht : T ⊆ D) :
    (nodes T lo hi).card + (nodes (double T lo hi M₁) lo hi).card ≤
      4*dim (rows (pairSum v lo hi) T) := by
  let U := nodes T lo hi
  let B := nodes (double T lo hi M₁) lo hi
  obtain ⟨n,hn⟩ := partners T lo hi M₁
  have hl : Layer v col U (U ∩ M₁) B n τ := by
    refine ⟨h.toFactors.mono (h.node_subset ht),inter_subset_left,double_mark,
      h.unique.mono (fun _ h' => (mem_inter.mp h').2),fun i hi' => (hn i hi').1,
      ?_,?_,fun i hi' => (hn i (mem_inter.mp (double_mark hi')).1).2.1 hi',?_⟩
    · intro i hi'
      obtain ⟨j,hj,he⟩ := (hn i hi').2.2
      have h0 := h.distinct _ (ht hj)
      rcases he with ⟨h1,h2⟩|⟨h1,h2⟩
      · rw [h2,h1]; exact h0.symm
      · rw [h2,h1]; exact h0
    · intro i hi' hh
      refine mem_inter.mpr ⟨(hn i hi').1,?_⟩
      obtain ⟨j,hj,he⟩ := (hn i hi').2.2
      have h0 := h.marker j (ht hj)
      have hn' : i ∉ M₁ := fun h' => hh (mem_inter.mpr ⟨hi',h'⟩)
      rcases he with ⟨h1,h2⟩|⟨h1,h2⟩
      · rw [h2]; exact h0.resolve_left (h1 ▸ hn')
      · rw [h2]; exact h0.resolve_right (h1 ▸ hn')
    · intro i hi' l hl' heq
      obtain ⟨him,hno⟩ := mem_sdiff.mp hi'
      obtain ⟨hi0,hi1⟩ := mem_inter.mp him
      obtain ⟨j,hj,he⟩ := (hn _ hi0).2.2
      apply h.timing j (ht hj) i (n i) he hi1 _ l (mem_inter.mp hl').2 heq
      intro hni
      apply hno
      rcases he with ⟨h1,h2⟩|⟨h1,h2⟩
      · rw [h1]
        exact at_left _ _ (mem_filter.mpr ⟨hj,h1 ▸ hi1,h2 ▸ hni⟩)
      · rw [h1]
        exact at_right _ _ (mem_filter.mpr ⟨hj,h2 ▸ hni,h1 ▸ hi1⟩)
  have hs : rows (Layer.link v n) U ≤ rows (pairSum v lo hi) T := by
    apply rows_le.mpr
    intro i h'
    obtain ⟨j,hj,he⟩ := (hn i h').2.2
    have h0 := row_mem (pairSum v lo hi) hj
    unfold Layer.link
    unfold pairSum at h0
    rcases he with ⟨h1,h2⟩|⟨h1,h2⟩
    · rw [h2,h1]; exact h0
    · rw [h2,h1,add_comm]; exact h0
  exact hl.layer_count.trans (Nat.mul_le_mul_left _ (dim_mono hs))

end Contacts
end
end RSF
