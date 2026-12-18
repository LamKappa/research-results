import RP.SF18.EraPreimage
namespace RSF
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {i : E} {d e : D} {S U W B : Finset V}
    {A Z L K : Finset (TrialID V E)} {p : V → ℚ}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C : Finset V}
variable (hc : ActualClock g P F h Y T)

variable {σ : Mask D}
def copies (g : Net V E D) (r : Era V E) (C : Finset V) (σ : Mask D) :=
  (localRows g r C).filter fun U => word g U = σ

include hc
theorem bad_preimage (hr : r ∈ T) (hq : q ∈ T) (hle : r.finish ≤ q.finish)
    (ha : Solo g P F q d) (hw : W ∈ positions g q d)
    (hn : copies g r (place g r d) (label g q d) = ∅) :
    ∃ B ⊆ localRows g r (place g r d), B.card = 2 ∧ ∀ U ∈ B, U ⊆ W := by
  obtain ⟨U,hu,huw⟩ := has_prior (hc.nested hr hq hle).1 hw
  have hu' := own_rows (hc.sound _ hr) (prior_wait (hc.nested hr hq hle).1 ha.1) hu
  have h : ¬ ∀ X ∈ localRows g r (place g r d), X ⊆ W → X=U := by
    intro he
    have ha : U ∈ copies g r (place g r d) (label g q d) :=
      mem_filter.mpr ⟨hu',preimage hc hr hq hle ha hw hu huw he⟩
    rw [hn] at ha; contradiction
  push Not at h
  obtain ⟨X,hx,hxw,hd⟩ := h
  refine ⟨{X,U},insert_subset hx (singleton_subset_iff.mpr hu'),by simp [hd],?_⟩
  intro Y hy
  rcases mem_insert.mp hy with h|h
  · rwa [h]
  · rwa [mem_singleton.mp h]

/-- The two targets cannot both have an extra preimage inside three
positions. One old occurrence of the full final signature is forced. -/
theorem four_if_absent (hr : r ∈ T) (hq : q ∈ T) (hle : r.finish ≤ q.finish)
    (ha : Solo g P F q d)
    (hn : copies g r (place g r d) (label g q d) = ∅) :
    4 ≤ (localRows g r (place g r d)).card := by
  obtain ⟨X,hX,hcX,hx⟩ := bad_preimage hc hr hq hle ha (mem_insert_self _ _) hn
  obtain ⟨Z,hZ,hcZ,hz⟩ := bad_preimage hc hr hq hle ha (mem_insert_of_mem (mem_singleton_self _)) hn
  have hd : Disjoint X Z := by
    apply disjoint_left.mpr
    intro U hu hu'
    have hm := (mem_filter.mp (hX hu)).1
    obtain ⟨v,hv⟩ := g.nonempty_part (mem_filter.mp hm).1
    exact ha.1 (g.walk_trans (g.walk_symm (g.in_block.mp (hx U hu hv)))
      (g.in_block.mp (hz U hu' hv)))
  have h := card_le_card (union_subset hX hZ)
  rw [card_union_of_disjoint hd,hcX,hcZ] at h
  exact h

theorem four (hr : r ∈ T) (hq : q ∈ T) (hle : r.finish ≤ q.finish)
    (ha : Solo g P F q d) :
    4 ≤ (localRows g r (place g r d)).card +
      (copies g r (place g r d) (label g q d)).card := by
  have h1 := hc.sound _ hr
  have h2 := at_least h1 (in_cluster h1 (prior_wait (hc.nested hr hq hle).1 ha.1))
  by_cases he : (localRows g r (place g r d)).card = 2
  · have h : copies g r (place g r d) (label g q d) = localRows g r (place g r d) :=
      filter_true_of_mem (fun _ hu => early_pair hc hr hq hle ha he hu)
    rw [h,he]
  rcases (copies g r (place g r d) (label g q d)).eq_empty_or_nonempty with hx|hx
  · exact (four_if_absent hc hr hq hle ha hx).trans (Nat.le_add_right _ _)
  · have := card_pos.mpr hx
    omega

end Era
end
end RSF

