import RP.SF85.Together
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

def regular (r : Era V E) (J : Finset V) := validZone g P F T a.scale a.shift r (chamber g r J)
theorem visible (hi : a.basic i) : i ∈ g.labels P h := by
  obtain ⟨J,hJ⟩ := card_pos.mp ((show 0<1 by decide).trans_eq hi.2.symm)
  obtain ⟨r,hr,U,hu,rfl,_⟩ := hi.1 J hJ
  exact appears_public a.clock hr hu

omit tune in
theorem isolate_id (ho : owners g P F i={J}) : g.isolate P F J i=i := by
  funext d
  by_cases hd : i d=0
  · simp [Net.isolate,hd]
  have hh : g.target P F d ∈ owners g P F i := owner_iff.mpr ⟨_,hd,rfl⟩
  rw [ho] at hh
  simp [Net.isolate,mem_singleton.mp hh]

theorem has_root (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (ho : owners g P F (word g U)={J}) (hlo : count g P F r J ≤ a.cap J) :
    a.basic (word g U) := by
  refine ⟨?_,by rw [ho,card_singleton]⟩
  intro K hk
  rw [ho,mem_singleton] at hk
  exact ⟨r,hr,U,hu,rfl,hk.symm ▸ hlo⟩

include a in
theorem singleton_owner (hr : r ∈ T) (hu : U ∈ traffic g P F r J)
    (hn : soloNow g P F r J) : owners g P F (word g U)={J} := by
  have hs := (seats_of a.clock hr hu).2
  exact eq_singleton_iff_unique_mem.mpr ⟨(mem_filter.mp hu).2,
    fun _ h => card_le_one.mp hn.le _ (hs h) _ (hs (mem_filter.mp hu).2)⟩

theorem regular_group (hr : r ∈ T) (hu : U ∈ traffic g P F r J) :
    a.normal r U ↔ a.regular r J := by
  obtain ⟨ha,hj⟩ := mem_filter.mp hu
  rw [normal,usualGroup,regular,(post_owner a.clock hr ha hj).2]

include a in
theorem pair_of_two (hr : r ∈ T) (hu : U ∈ traffic g P F r J) (ht : count g P F r J=2)
    (ho : owners g P F (word g U)={J}) : word g U=finalMask g P F T J := by
  obtain ⟨ha,hj⟩ := mem_filter.mp hu
  exact (isolate_id ho).symm.trans (two_rows a.clock hr ha hj ht)

theorem root_pure (hr : r ∈ T) (hu : U ∈ traffic g P F r J)
    (ho : owners g P F (word g U)={J})
    (hv : a.regular r J ∨ count g P F r J ≤ 4) : a.basic (word g U) := by
  apply a.has_root hr (mem_filter.mp hu).1 ho
  refine le_trans ?_ (a.low _)
  rcases hv with hv|hv
  · exact ((still_usual hv.1) _ (card_pos.mpr ⟨U,hu⟩) rfl).1
  · exact hv.trans (le_trans (by decide : 4≤10) big)

theorem root_final (he : ever g P F T J 2) : a.basic (finalMask g P F T J) := by
  obtain ⟨r,hr,hs,hn⟩ := he
  obtain ⟨U,hu⟩ := card_pos.mp (show 0 < (traffic g P F r J).card by
    change 0 < count g P F r J;omega)
  have ho := a.singleton_owner hr hu hs
  rw [←a.pair_of_two hr hu hn ho]
  exact a.root_pure hr hu ho (Or.inr (by omega))

include a in
theorem final_owner (he : ever g P F T J 2) :
    owners g P F (finalMask g P F T J)={J} := by
  obtain ⟨r,hr,hs,hn⟩ := he
  obtain ⟨U,hu⟩ := card_pos.mp (show 0 < (traffic g P F r J).card by
    change 0 < count g P F r J;omega)
  have ho := a.singleton_owner hr hu hs
  rw [←a.pair_of_two hr hu hn ho]
  exact ho

theorem found (hi : a.basic i) (ho : owners g P F i={J}) :
    ∃ d ∈ a.pivot J,i d ≠ 0 := by
  exact a.pivots hi.1 (by rw [ho];simp)

include a in
theorem active_last (he : ever g P F T J 2) :
    g.lastVisit P h (finalMask g P F T J) = age g P F T J := by
  obtain ⟨d,hd,hh⟩ := last_paid a.history (a.visible (a.root_final he))
  rw [hh,Net.death,use_name a.clock a.history]
  exact (last_iff.mp hd).2

omit tune in
theorem singleton (hu : U ∈ traffic g P F r J)
    (h₁ : (owners g P F (word g U)).card=1) :
    owners g P F (word g U)={J} :=
  eq_singleton_iff_unique_mem.mpr ⟨(mem_filter.mp hu).2,
    fun _ h => card_le_one.mp h₁.le _ h _ (mem_filter.mp hu).2⟩
end Scene

end Era.Season
end
end R85
