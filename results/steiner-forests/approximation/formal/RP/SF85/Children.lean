import RP.SF85.BasicLife
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {i : E} {d e : D} {S U W B : Finset V}
    {A Z L K : Finset (TrialID V E)}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era.Season
variable [tune : Precision]
variable {C : Finset V}
variable [Fintype D] {σ : Mask D}
variable (hc : ActualClock g P F h Y T)
variable {J J' : Finset V}
variable {l : Shift} {m : Finset V → ℕ}


namespace Scene
variable (a : Scene g P F h Y T) {i : Mask D}

def preSeats (g : Net V E D) (P F : Finset E) (r : Era V E) (J W : Finset V) :=
  (traffic g P F r J).filter fun U => U ⊆ W

omit tune in
theorem prior_seat (ho : r.old ⊆ q.old) (hw : W ∈ traffic g P F q J) :
    (preSeats g P F r J W).Nonempty := by
  obtain ⟨d,hd,h1,h2⟩ := owner_row.mp hw
  obtain ⟨U,hu,hs⟩ := has_prior ho h2
  exact ⟨U,mem_filter.mpr ⟨owner_row.mpr ⟨d,hd,prior_wait ho h1,hu⟩,hs⟩⟩

omit tune in
theorem same_parent (hw : W ∈ traffic g P F q J) (hb : B ∈ traffic g P F q J)
    (hu : U ∈ preSeats g P F r J W) (hv : U ∈ preSeats g P F r J B) : W=B := by
  obtain ⟨x,hx⟩ := g.nonempty_part (parent_part (mem_filter.mp (mem_filter.mp hu).1).1)
  exact ((g.eq_of_in_part (parent_part (mem_filter.mp hw).1) _).mp
     ((mem_filter.mp hu).2 hx)).trans
    ((g.eq_of_in_part (parent_part (mem_filter.mp hb).1) _).mp ((mem_filter.mp hv).2 hx)).symm

omit tune in
theorem no_close (ho : r.old ⊆ q.old) (hw : W ∈ traffic g P F q J)
    (hx : preSeats g P F r J W={U}) (hd : g.target P F d=J) (hd' : word g U d ≠ 0) :
    waits g q d ∧ W ∈ positions g q d := by
  have hf : U ∈ preSeats g P F r J W := by rw [hx];simp
  obtain ⟨hu,hs⟩ := mem_filter.mp hf
  obtain ⟨h1,h2⟩ := (on_row (mem_filter.mp hu).1).mp hd'
  have hW := parent_part (mem_filter.mp hw).1
  have hw' : waits g q d := by
    by_contra hn
    obtain ⟨hx',hy'⟩ := enclosed h2 hs hW hn
    have here (X) (hX : X ∈ positions g r d) (ht : X ⊆ W) : X=U := by
      have h' : X ∈ preSeats g P F r J W :=
        mem_filter.mpr ⟨owner_row.mpr ⟨_,hd,h1,hX⟩,ht⟩
      rwa [hx,mem_singleton] at h'
    have hleft := here _ (mem_insert_self _ _)
      (inside_block ho (g.mem_parts _ _) hW (g.block_self _ _) hx')
    have hright := here _ (mem_insert_of_mem (mem_singleton_self _))
      (inside_block ho (g.mem_parts _ _) hW (g.block_self _ _) hy')
    exact h1 (g.block_eq.mp (hleft.trans hright.symm))
  obtain ⟨S,ha,hS⟩ := lifts_to ho h2
  have hB : S ∈ traffic g P F q J := owner_row.mpr ⟨_,hd,hw',ha⟩
  exact ⟨hw',(same_parent hw hB hf (mem_filter.mpr ⟨hu,hS⟩)).symm ▸ ha⟩

include a
theorem solo_target (hr : r ∈ T) (hu : U ∈ traffic g P F r J)
    (h : soloNow g P F r J) (hd : word g U d ≠ 0) : g.target P F d=J := by
  have ht : g.target P F d ∈ owners g P F (word g U) := owner_iff.mpr ⟨_,hd,rfl⟩
  rwa [a.singleton_owner hr hu h,mem_singleton] at ht

theorem inherited (hr : r ∈ T) (hq : q ∈ T) (ho : r.old ⊆ q.old)
    (hw : W ∈ traffic g P F q J) (hs : soloNow g P F r J) (hp : soloNow g P F q J)
    (hx : preSeats g P F r J W={U}) : word g U=word g W := by
  have hf : U ∈ preSeats g P F r J W := by rw [hx];simp
  have hu := (mem_filter.mp hf).1
  funext d
  have hiff : word g U d ≠ 0 ↔ word g W d ≠ 0 := by
    rw [on_row (mem_filter.mp hw).1]
    refine ⟨fun h => no_close ho hw hx (a.solo_target hr hu hs h) h,?_⟩
    rintro ⟨hn,hpos⟩
    obtain ⟨B,hb,ht⟩ := has_prior ho hpos
    have he := a.solo_target hq hw hp (at_site hn hpos).2
    have h' : B ∈ preSeats g P F r J W :=
      mem_filter.mpr ⟨owner_row.mpr ⟨_,he,prior_wait ho hn,hb⟩,ht⟩
    rw [hx,mem_singleton] at h'
    exact h' ▸ (at_site (prior_wait ho hn) hb).2
  rcases bit_cases (word g U d) with h|h
  · exact h.trans (not_not.mp (mt hiff.mpr (not_not.mpr h))).symm
  exact h.trans ((bit_cases _).resolve_left (hiff.mp (ne_zero_of_eq_one h))).symm

omit a in
omit tune in
theorem carried {R : Finset (Finset V)} (hR : R ⊆ traffic g P F q J)
    (A : Finset (Finset V)) (hA : ∀ W ∈ R,preSeats g P F r J W ⊆ A) :
    ∑ W ∈ R,(preSeats g P F r J W).card ≤ A.card := by
  have hd : (↑R : Set (Finset V)).PairwiseDisjoint (preSeats g P F r J) :=
    fun _ hw _ hb hn => disjoint_left.mpr fun _ hu hv =>
      hn (same_parent (hR hw) (hR hb) hu hv)
  rw [←card_biUnion hd]
  exact card_le_card (biUnion_subset.mpr hA)
end Scene

end Era.Season
end
end R85
