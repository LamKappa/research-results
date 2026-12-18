import RP.SF85.EraFour
namespace R85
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


include hc
theorem lead_full (hq : q ∈ T) (ha : Solo g P F q d) :
    label g q d = g.leadWord P F q.old (g.target P F d) := by
  funext e
  have he : waits g q e ∧ place g q e = place g q d ↔
      g.target P F e = g.target P F d ∧ ¬g.walk q.old (g.ask e).1 (g.ask e).2 := by
    constructor
    · intro h
      exact ⟨(ha.owner (pendingSet_iff.mpr h)).symm,h.1⟩
    · exact fun h => ⟨h.2,owner_place hc hq h.1⟩
  simp only [label,pendingSet,he,Net.leadWord]

theorem solo_twin (hq : q ∈ T) (ha : Solo g P F q d) :
    g.twin P F q.old (g.target P F d) := by
  intro i j hi hj
  have he (l : D) (hl : g.leadWord P F q.old (g.target P F d) l ≠ 0) :
      positions g q l = localRows g q (place g q d) := by
    rw [← lead_full hc hq ha] at hl
    obtain ⟨hw,hp⟩ := pendingSet_iff.mp hl
    exact same_spot (hc.sound _ hq) ha.2.1 hw hp
  have h := (he i hi).trans (he j hj).symm
  have h1 : waits g q i := (pendingSet_iff.mp
    (show label g q d i ≠ 0 by rwa [lead_full hc hq ha])).1
  have hne := mt g.block_eq.mp h1
  have hx : g.block q.old (g.ask i).1 ∈ positions g q j := by rw [← h]; exact mem_insert_self _ _
  have hy : g.block q.old (g.ask i).2 ∈ positions g q j := by
    rw [← h]; exact mem_insert_of_mem (mem_singleton_self _)
  simp only [positions,mem_insert,mem_singleton] at hx hy
  simp only [← g.block_eq]
  rcases hx with he|he <;> rcases hy with he'|he'
  · exact (hne (he.trans he'.symm)).elim
  · exact .inl ⟨he,he'⟩
  · exact .inr ⟨he,he'⟩
  · exact (hne (he.trans he'.symm)).elim

theorem lead_project (hq : q ∈ T) (ha : Solo g P F q d)
    (hr : r ∈ T) (hqr : q.finish ≤ r.finish)
    (hu : U ∈ g.active r.old) (hd : word g U d ≠ 0) :
    g.isolate P F (g.target P F d) (word g U) = label g q d := by
  have hn : g.isolate P F (g.target P F d) (word g U) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 d
    simp [Net.isolate] at h1
    exact hd h1
  have hclosed : g.closed q.old (Net.tag U) :=
    fun _ hi => g.active_closed hu _ ((hc.nested hq hr hqr).1 hi)
  rw [lead_full hc hq ha]
  exact Net.twin_project (solo_twin hc hq ha) hclosed hn

theorem at_pure (hq : q ∈ T) (ha : Solo g P F q d)
    (hr : r ∈ T) (hqr : q.finish ≤ r.finish)
    (hu : U ∈ g.active r.old) (hd : word g U d ≠ 0) (hn : ¬g.multiOwner P F (word g U)) :
    word g U = label g q d := by
  rw [← lead_project hc hq ha hr hqr hu hd]
  funext e
  by_cases he : word g U e = 0
  · simp [Net.isolate,he]
  have heq : g.target P F e = g.target P F d := by
    by_contra hne
    exact hn ⟨e,d,he,hd,hne⟩
  simp [Net.isolate,heq]

/-- A mixed post word involving the terminal pair cannot have any
earlier occurrence, even if it was one-sided at that time. -/
theorem no_before (hq : q ∈ T) (ha : Solo g P F q d)
    (hr : r ∈ T) (hqr : q.finish ≤ r.finish)
    (hu : U ∈ g.active r.old) (hd : word g U d ≠ 0) (hm : g.multiOwner P F (word g U))
    (hz : z ∈ T) (hv : W ∈ g.active z.old) (he : word g W = word g U) :
    q.finish < z.finish := by
  by_contra! hn
  have ho (e : D) (huser : word g U e ≠ 0) : g.target P F d = g.target P F e := by
    have h1 := prior_wait (hc.nested hq hr hqr).1 ((on_row hu).mp huser).1
    have h2 := common (hc.sound _ hz) hv (show word g W e ≠ 0 by rwa [he])
      (show word g W d ≠ 0 by rwa [he])
    exact ha.owner (pendingSet_iff.mpr ⟨h1,nest_places (hc.nested hz hq hn).2 h2⟩)
  obtain ⟨i,j,hi,hj,hneq⟩ := hm
  exact hneq ((ho i hi).symm.trans (ho j hj))

end Era
end
end R85

