import RP.SF85.EraCells
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {i : E} {d e : D} {S U W B : Finset V}
    {A Z L K : Finset (TrialID V E)} {p : V → ℚ}
variable {r q z : Era V E} {T : Finset (Era V E)}

abbrev ActualClock (g : Net V E D) (P F : Finset E) (h : History E) (Y : ℚ)
    (T : Finset (Era V E)) := Clock g P (Net.realIds V (P ∪ F)) h 0 Y T
namespace Era
variable {C : Finset V}


theorem nest_places (hq : r.cmp ⊆ q.cmp) (h : place g r d = place g r e) :
    place g q d = place g q e :=
  g.overlay.block_eq.mpr (g.overlay.lift_walk (g.overlay.block_eq.mp h) hq)

theorem owner_place (hc : ActualClock g P F h Y T) (hr : r ∈ T)
    (ha : g.target P F d = g.target P F e) :
    place g r d = place g r e :=
  g.overlay.block_eq.mpr (g.overlay.lift_walk
    (g.real_walk.mpr (g.block_eq.mp ha)) (hc.origin _ hr).2.2)

theorem inside_block (ho : r.old ⊆ q.old)
    (hu : U ∈ g.parts r.old) (hv : W ∈ g.parts q.old) (h : x ∈ U) (h' : x ∈ W) :
    U ⊆ W := by
  intro y hy
  have he := g.lift_walk (g.same_part hu hy h) ho
  rw [(g.eq_of_in_part hv _).mp h']
  exact g.in_block.mpr he

theorem lifts_to (ho : r.old ⊆ q.old) (hu : U ∈ positions g r d) :
    ∃ W ∈ positions g q d, U ⊆ W := by
  rcases mem_insert.mp hu with hu|hu
  · rw [hu]
    exact ⟨_,mem_insert_self _ _,fun _ h => g.in_block.mpr (g.lift_walk (g.in_block.mp h) ho)⟩
  · rw [mem_singleton.mp hu]
    exact ⟨_,mem_insert_of_mem (mem_singleton_self _),
      fun _ h => g.in_block.mpr (g.lift_walk (g.in_block.mp h) ho)⟩

theorem has_prior (ho : r.old ⊆ q.old) (hw : W ∈ positions g q d) :
    ∃ U ∈ positions g r d, U ⊆ W := by
  rcases mem_insert.mp hw with hw|hw
  · rw [hw]
    exact ⟨_,mem_insert_self _ _,fun _ h => g.in_block.mpr (g.lift_walk (g.in_block.mp h) ho)⟩
  · rw [mem_singleton.mp hw]
    exact ⟨_,mem_insert_of_mem (mem_singleton_self _),
      fun _ h => g.in_block.mpr (g.lift_walk (g.in_block.mp h) ho)⟩

theorem unshared
    (hq : waits g q d) (hr : waits g r d) (hw : W ∈ positions g r d)
    (hu : U ∈ positions g q d) (hv : U ⊆ W) (hb : B ∈ positions g q d) (hne : B ≠ U) :
    ¬ B ⊆ W := by
  intro h
  have hfull : positions g q d ⊆ {U,B} := by
    have hs : {U,B} ⊆ positions g q d := insert_subset hu (singleton_subset_iff.mpr hb)
    exact (eq_of_subset_of_card_le hs (by rw [two_positions hq];simp [Ne.symm hne])).symm.subset
  have hold (X) (hh : X ∈ positions g q d) : X ⊆ W := by
    rcases mem_insert.mp (hfull hh) with he|he
    · exact he.symm ▸ hv
    · exact (mem_singleton.mp he).symm ▸ h
  have h1 := hold _ (mem_insert_self _ _) (g.block_self _ _)
  have h2 := hold _ (mem_insert_of_mem (mem_singleton_self _)) (g.block_self _ _)
  exact hr (g.same_part (mem_filter.mp (at_site hr hw).1).1 h1 h2)

def Solo (g : Net V E D) (P F : Finset E) (q : Era V E) (d : D) : Prop :=
  waits g q d ∧ (localRows g q (place g q d)).card = 2 ∧
    ¬g.multiOwner P F (pendingSet g q (place g q d))

def label (g : Net V E D) (q : Era V E) (d : D) := pendingSet g q (place g q d)

theorem Solo.user (hs : Solo g P F q d) : label g q d d ≠ 0 :=
  pendingSet_iff.mpr ⟨hs.1,rfl⟩

theorem Solo.owner (hs : Solo g P F q d) (he : label g q d e ≠ 0) :
    g.target P F d = g.target P F e := by
  by_contra h
  exact hs.2.2 ⟨d,e,hs.user,he,h⟩

theorem Solo.rows (hs : Solo g P F q d) (hq : Sound g q) (h : U ∈ localRows g q (place g q d)) :
    word g U = label g q d := pair_row hq hs.2.1 h

end Era
end
end R85

