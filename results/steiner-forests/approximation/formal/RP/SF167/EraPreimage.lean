import RP.SF167.EraLinks
namespace R67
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

theorem enclosed (hu : U ∈ positions g r d) (hh : U ⊆ W) (hw : W ∈ g.parts q.old)
    (hq : ¬ waits g q d) : (g.ask d).1 ∈ W ∧ (g.ask d).2 ∈ W := by
  have he : (g.ask d).1 ∈ W ↔ (g.ask d).2 ∈ W := by
    rw [g.eq_of_in_part hw,g.eq_of_in_part hw,g.block_eq.mpr (not_not.mp hq)]
  rcases mem_insert.mp hu with h|h
  · rw [h] at hh
    exact ⟨hh (g.block_self _ _),he.mp (hh (g.block_self _ _))⟩
  · rw [mem_singleton.mp h] at hh
    exact ⟨he.mpr (hh (g.block_self _ _)),hh (g.block_self _ _)⟩

include hc
theorem preimage (hr : r ∈ T) (hq : q ∈ T) (hle : r.finish ≤ q.finish)
    (ha : Solo g P F q d) (hw : W ∈ positions g q d)
    (hu : U ∈ positions g r d) (huw : U ⊆ W)
    (hone : ∀ B ∈ localRows g r (place g r d), B ⊆ W → B=U) :
    word g U = label g q d := by
  obtain ⟨ho,hm⟩ := hc.nested hr hq hle
  have hr' := hc.sound _ hr
  have hq' := hc.sound _ hq
  have hact := prior_wait ho ha.1
  have hu' := own_rows hr' hact hu
  have hw' := (mem_filter.mp (at_site ha.1 hw).1).1
  funext e
  have hiff : word g U e ≠ 0 ↔ label g q d e ≠ 0 := by
    constructor
    · intro he
      obtain ⟨h1,h2,h3⟩ := knows hr' hu' he
      apply pendingSet_iff.mpr
      refine ⟨?_,nest_places hm h2⟩
      by_contra hn
      obtain ⟨hx,hy⟩ := enclosed h3 huw hw' hn
      have hc' (X) (hh : X ∈ positions g r e) (ht : X ⊆ W) : X=U := by
        apply hone _ _ ht
        rw [← h2]
        exact own_rows hr' h1 hh
      have hleft := hc' _ (mem_insert_self _ _)
        (inside_block ho (g.mem_parts _ _) hw' (g.block_self _ _) hx)
      have hright := hc' _ (mem_insert_of_mem (mem_singleton_self _))
        (inside_block ho (g.mem_parts _ _) hw' (g.block_self _ _) hy)
      exact h1 (g.block_eq.mp (hleft.trans hright.symm))
    · intro he
      have ht := (pendingSet_iff.mp he).1
      have hw'' : word g W e ≠ 0 := by rwa [ha.rows hq' (own_rows hq' ha.1 hw)]
      obtain ⟨B,hB,hs⟩ := has_prior ho ((on_row (at_site ha.1 hw).1).mp hw'').2
      have ht' := prior_wait ho ht
      have hh := own_rows hr' ht' hB
      rw [← owner_place hc hr (ha.owner he)] at hh
      rw [← hone _ hh hs]
      exact (at_site ht' hB).2
  rcases bit_cases (word g U e) with h|h
  · exact h.trans (not_not.mp (mt hiff.mpr (not_not.mpr h))).symm
  exact h.trans ((bit_cases _).resolve_left (hiff.mp (ne_zero_of_eq_one h))).symm

theorem early_pair (hr : r ∈ T) (hq : q ∈ T) (hle : r.finish ≤ q.finish)
    (ha : Solo g P F q d) (h2 : (localRows g r (place g r d)).card = 2)
    (hu : U ∈ localRows g r (place g r d)) :
    word g U = label g q d := by
  have ho := (hc.nested hr hq hle).1
  have hd := prior_wait ho ha.1
  have he := same_spot (hc.sound _ hr) h2 hd rfl
  have hu' : U ∈ positions g r d := by rwa [he]
  obtain ⟨W,hw,hsub⟩ := lifts_to ho hu'
  refine preimage hc hr hq hle ha hw hu' hsub ?_
  intro B hB hs
  rw [← he] at hB
  by_contra hne
  exact unshared hd ha.1 hw hu' hsub hB hne hs

end Era
end
end R67
