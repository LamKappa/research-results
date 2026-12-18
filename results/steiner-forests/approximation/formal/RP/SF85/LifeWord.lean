import RP.SF85.EventTime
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
variable [Fintype D] {σ : Mask D}
variable (hc : ActualClock g P F h Y T)
variable {J J' : Finset V}
variable {l : Shift} {m : Finset V → ℕ}


def finalMask (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (J : Finset V) : Mask D :=
  fun d => if g.target P F d=J ∧ during g T d = age g P F T J then 1 else 0

theorem last_iff :
    finalMask g P F T J d ≠ 0 ↔ g.target P F d=J ∧ during g T d=age g P F T J := by
  simp [finalMask]

omit [Fintype D] in
theorem lead_iff :
    g.leadWord P F r.old J d ≠ 0 ↔ g.target P F d=J ∧ waits g r d := by
  simp [Net.leadWord,waits]

theorem twin_rows (h2 : count g P F q J = 2) (hd : g.target P F d=J)
    (hw : waits g q d) : positions g q d = traffic g P F q J :=
  eq_of_subset_of_card_le (hd ▸ positions_of_demand (P:=P) (F:=F) hw)
    (by rw [two_positions hw];exact h2.le)

theorem only_two (h2 : count g P F q J = 2) : g.twin P F q.old J := by
  intro i j hi hj
  have he (l : D) (hl : g.leadWord P F q.old J l ≠ 0) :
      positions g q l = traffic g P F q J :=
    twin_rows h2 (lead_iff.mp hl).1 (lead_iff.mp hl).2
  have h := (he i hi).trans (he j hj).symm
  have h1 := (lead_iff.mp hi).2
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


omit [Fintype D] in
theorem same_wait {J : Finset V} (hle : q.old ⊆ r.old)
    (hd : g.leadWord P F q.old J d ≠ 0) (he : g.leadWord P F q.old J e ≠ 0)
    (ht : g.twin P F q.old J) : waits g r d ↔ waits g r e := by
  unfold waits
  rcases ht d e hd he with ⟨h1,h2⟩|⟨h1,h2⟩
  · have ha := g.lift_walk h1 hle
    have hb := g.lift_walk h2 hle
    exact not_congr ⟨fun h => g.walk_trans (g.walk_symm ha) (g.walk_trans h hb),
      fun h => g.walk_trans ha (g.walk_trans h (g.walk_symm hb))⟩
  · have ha := g.lift_walk h1 hle
    have hb := g.lift_walk h2 hle
    exact not_congr ⟨fun h => g.walk_symm (g.walk_trans (g.walk_symm ha) (g.walk_trans h hb)),
      fun h => g.walk_trans ha (g.walk_trans (g.walk_symm h) (g.walk_symm hb))⟩


theorem ownership_eq : g.isolate P F J σ ≠ 0 ↔ J ∈ owners g P F σ := by
  rw [owner_iff]
  constructor
  · intro hn
    by_contra! h0
    apply hn
    funext d
    by_cases he : σ d = 0
    · simp [Net.isolate,he]
    · simp [Net.isolate,h0 d he]
  · rintro ⟨d,hd,he⟩ h0
    have hx := congrFun h0 d
    simp [Net.isolate,he] at hx
    exact hd hx

include hc
theorem final_eq (hq : q ∈ T) (h2 : count g P F q J = 2) :
    g.leadWord P F q.old J = finalMask g P F T J := by
  obtain ⟨d,hd,hd',hd''⟩ := last_active hc (J:=J) ⟨q,hq,by omega⟩
  have hq' := hd'' _ hq (by omega)
  funext e
  have he : (g.target P F e = J ∧ ¬g.walk q.old (g.ask e).1 (g.ask e).2) ↔
      (g.target P F e = J ∧ during g T e = age g P F T J) := by
    constructor
    · rintro ⟨h₁,h₂⟩
      refine ⟨h₁,?_⟩
      rw [←hd']
      apply sum_congr rfl
      intro r hr
      have hw : waits g r e ↔ waits g r d := by
        rcases le_total r.finish q.finish with h|h
        · have hm := (hc.nested hr hq h).1
          exact iff_of_true (prior_wait hm h₂) (prior_wait hm hq')
        · exact same_wait (hc.nested hq hr h).1 (lead_iff.mpr ⟨h₁,h₂⟩)
             (lead_iff.mpr ⟨hd,hq'⟩) (only_two h2)
      simp only [timeAt,hw]
    · rintro ⟨h₁,h₂⟩
      exact ⟨h₁,(wait_test hc hq).mpr (by rw [h₂];exact owner_age hc hq (by omega))⟩
  simp only [Net.leadWord,finalMask,he]

theorem two_rows (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hj : J ∈ owners g P F (word g U)) (ht : count g P F r J=2) :
    g.isolate P F J (word g U) = finalMask g P F T J :=
  (Net.twin_project (only_two ht) (g.active_closed hu) (ownership_eq.mpr hj)).trans
    (final_eq hc hr ht)

theorem terminal_present (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hj : J ∈ owners g P F (word g U)) (ht : count g P F r J=2)
    (hd : finalMask g P F T J d ≠ 0) :
    word g U d ≠ 0 := by
  have h1 := (last_iff.mp hd).1
  rw [← two_rows hc hr hu hj ht] at hd
  simpa only [Net.isolate,LinearMap.coe_mk,AddHom.coe_mk,ite_eq_left h1] using hd

end Era
end
end R85

