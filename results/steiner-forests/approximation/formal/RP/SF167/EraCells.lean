import RP.SF167.EraUsers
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


theorem in_cluster (hr : Sound g r) (h : waits g r d) : place g r d ∈ clusters g r := by
  have hh : g.pending r.old (g.ask d).1 := ⟨_,h,d,Or.inl rfl⟩
  obtain ⟨v,hv,hw⟩ := hr.1.full _ hh
  exact mem_image.mpr ⟨v,hv,(g.overlay.block_eq.mpr
    (hr.2.2 _ hh v (hr.1.valid _ hv) hw)).symm⟩

theorem attached (hr : Sound g r) (h : C ∈ clusters g r) :
    ∃ d, waits g r d ∧ place g r d = C := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  obtain ⟨w,hopen,d,he⟩ := hr.1.valid _ hv
  refine ⟨d,?_,?_⟩
  · unfold waits
    rcases he with h1|h1
    · simpa only [h1] using hopen
    · rw [h1]
      exact fun hw => hopen (g.walk_symm hw)
  · unfold place
    rcases he with h1|h1
    · rw [h1]
    · have hh : g.overlay.walk r.cmp (g.ask d).1 (g.ask d).2 := hr.2.1 d
      rw [h1] at hh ⊢
      exact g.overlay.block_eq.mpr hh

theorem assigned (hr : Sound g r) (hu : U ∈ g.active r.old) :
    holder g r U ∈ clusters g r := by
  obtain ⟨d,hd⟩ := user hu
  rw [holder_eq hr hu hd]
  exact in_cluster hr ((on_row hu).mp hd).1

theorem own_rows (hr : Sound g r) (h : waits g r d) :
    positions g r d ⊆ localRows g r (place g r d) := by
  intro U hu
  obtain ⟨ha,hb⟩ := at_site h hu
  exact mem_filter.mpr ⟨ha,holder_eq hr ha hb⟩

theorem at_least (hr : Sound g r) (h : C ∈ clusters g r) :
    2 ≤ (localRows g r C).card := by
  obtain ⟨d,hd,rfl⟩ := attached hr h
  exact (two_positions hd).symm.trans_le (card_le_card (own_rows hr hd))

theorem sum_locally (hr : Sound g r) (f : Finset V → ℚ) :
    (∑ C ∈ clusters g r, ∑ U ∈ localRows g r C, f U) =
      ∑ U ∈ g.active r.old, f U :=
  sum_fiberwise_of_maps_to (g:=holder g r) (fun _ hu => assigned hr hu) f

theorem knows (hr : Sound g r) (hu : U ∈ localRows g r C) (hd : word g U d ≠ 0) :
    waits g r d ∧ place g r d = C ∧ U ∈ positions g r d := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hu
  obtain ⟨h3,h4⟩ := (on_row h1).mp hd
  exact ⟨h3,(holder_eq hr h1 hd).symm.trans h2,h4⟩

theorem same_spot (hr : Sound g r) (h1 : (localRows g r C).card = 2)
    (he : waits g r d) (h2 : place g r d = C) : positions g r d = localRows g r C := by
  subst C
  exact eq_of_subset_of_card_le (own_rows hr he) (h1.trans (two_positions he).symm).le

/-- If two locations remain, their words are identical and equal the
full set of active names of that group. -/
theorem pair_row (hr : Sound g r) (hc : (localRows g r C).card = 2)
    (hu : U ∈ localRows g r C) : word g U = pendingSet g r C := by
  funext d
  have iff : word g U d ≠ 0 ↔ pendingSet g r C d ≠ 0 := by
    rw [pendingSet_iff]
    constructor
    · intro hd
      obtain ⟨h1,h2,_⟩ := knows hr hu hd
      exact ⟨h1,h2⟩
    · rintro ⟨h1,h2⟩
      exact (at_site h1 ((same_spot hr hc h1 h2).symm ▸ hu)).2
  rcases bit_cases (word g U d) with h|h
  · exact h.trans (not_not.mp (mt iff.mpr (not_not.mpr h))).symm
  · exact h.trans ((bit_cases _).resolve_left (iff.mp (ne_zero_of_eq_one h))).symm

end Era
end
end R67
