import RP.SF167.ThinTransfer
namespace R67
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {e e₁ e₂ : E} {d : D} {S U B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C J J' : Finset V} [Fintype D] {i j σ : Mask D}
  {I I' : Finset (Mask D)}

namespace Season
variable {m : Finset V → ℕ} {Q : Finset (Finset V)} {R : Finset D}
    {f : Finset V → Finset D} {b : Finset (Mask D)}

namespace Tracks
open Clusters
variable {d' : D} {v v' z₀ : V} {w₀ : Finset V} {p₀ : Bool → V}


def post (g : Net V E D) (r : Era V E) (v : V) := g.block r.old v

omit [DecidableEq V] [Fintype D] in
theorem post_mem (g : Net V E D) (r : Era V E) (v : V) : v ∈ post g r v :=
  g.block_self ..

omit [Fintype D] in
theorem in_post (h : U ∈ g.active r.old) (hv : v ∈ U) : post g r v=U :=
  ((g.eq_of_in_part (parent_part h) _).mp hv).symm

omit [DecidableEq V] [Fintype D] in
theorem keep (hs : r.old ⊆ q.old) (h : post g r v=post g r v') :
    post g q v=post g q v' := g.block_eq.mpr (g.lift_walk (g.block_eq.mp h) hs)

theorem common_point (h : count g P F r J ≤ 3)
    (hd : g.target P F d=J) (h₀ : waits g r d)
    (he : g.target P F d'=J) (h₁ : waits g r d') :
    ∃ U,U ∈ positions g r d ∧ U ∈ positions g r d' := by
  have hsub : positions g r d ∪ positions g r d' ⊆ traffic g P F r J :=
    union_subset (hd ▸ positions_of_demand (P:=P) (F:=F) h₀)
      (he ▸ positions_of_demand (P:=P) (F:=F) h₁)
  have hx := (card_le_card hsub).trans h
  by_contra! hn
  have hd : Disjoint (positions g r d) (positions g r d') := disjoint_left.mpr hn
  rw [card_union_of_disjoint hd,two_positions h₀,two_positions h₁] at hx
  omega

omit [Fintype D] in
theorem merge_at (hs : r.old ⊆ q.old) (hu : U ∈ positions g r d) (hv : v ∈ U)
    (h : ¬waits g q d) : post g q v=post g q (g.ask d).1 := by
  have he : post g r v=post g r (g.ask d).1 ∨ post g r v=post g r (g.ask d).2 := by
    rcases mem_insert.mp hu with hh|hh
    · subst U;exact .inl (g.block_eq.mpr (g.in_block.mp hv))
    rw [mem_singleton.mp hh] at hv
    exact .inr (g.block_eq.mpr (g.in_block.mp hv))
  rcases he with hh|hh
  · exact keep hs hh
  exact (keep hs hh).trans (g.block_eq.mpr (not_not.mp h)).symm

omit [Fintype D] in
theorem into_pair (hs : r.old ⊆ q.old) (hu : U ∈ positions g r d) (hv : v ∈ U) :
    post g q v ∈ positions g q d := by
  obtain ⟨B,hB,hsub⟩ := lifts_to hs hu
  have hx : B ∈ g.parts q.old := by
    rcases mem_insert.mp hB with h|h
    · rw [h];exact g.mem_parts ..
    rw [mem_singleton.mp h];exact g.mem_parts ..
  rwa [show post g q v=B from ((g.eq_of_in_part hx _).mp (hsub hv)).symm]

theorem survive (hs : r.old ⊆ q.old) (h : count g P F r J ≤ 3)
    (h₁ : 0 < count g P F q J) (hv : post g r v ∈ traffic g P F r J) :
    post g q v ∈ traffic g P F q J := by
  obtain ⟨d,hd,hw,hu⟩ := owner_row.mp hv
  by_cases hm : waits g q d
  · exact owner_row.mpr ⟨d,hd,hm,into_pair hs hu (post_mem ..)⟩
  obtain ⟨e,he,he'⟩ := occupied_iff.mp h₁
  obtain ⟨B,hB,hB'⟩ := common_point h hd hw he (prior_wait hs he')
  obtain ⟨x,hx⟩ := g.nonempty_part (parent_part (at_site hw hB).1)
  rw [(merge_at hs hu (post_mem ..) hm).trans (merge_at hs hB hx hm).symm]
  exact owner_row.mpr ⟨e,he,he',into_pair hs hB' hx⟩
end Tracks
end Season
end Era
end
end R67
