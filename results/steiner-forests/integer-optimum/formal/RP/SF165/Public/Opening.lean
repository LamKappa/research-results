import RP.SF165.Public.Elected
import RP.SF165.Stop.Interface
import RP.SF167.Factors
import RP.SF167.Residual

namespace R65.Public
noncomputable section
open R67 R67.Net Finset QCode Tempo.Sweep
open scoped Classical
variable {V E D : Type} [DecidableEq V] [DecidableEq E] [Fintype V]
  {g : Net V E D} {P Q I F : Finset E} {h : History E} {s t : ℚ}
  {w : E → ℚ} {x y z : V} {d e f : D} {S U B : Finset V} {i : E}
  {l : List (Line E)} {ρ : D → ℕ} {p : V → ℚ}


omit [DecidableEq V] in
theorem component (hf : g.completes P F) (hb : beside g x d) :
    g.block (P ∪ F) x = g.target P F d := by
  rcases hb with rfl|rfl
  · rfl
  · exact (g.block_eq.mpr (hf d)).symm

variable [Fintype D]

theorem second_seat (hf : g.completes P F) (ha : Stable g ρ P)
    (hx : x ∈ elected g ρ P) :
    ∃ y ∈ elected g ρ P, y ≠ x ∧ g.walk (P ∪ F) x y ∧ rank g ρ x ≤ rank g ρ y := by
  obtain ⟨d,hd,ho⟩ := pending (elect_iff.mp hx).1
  obtain ⟨e,he,hm⟩ := best ρ hd
  have hw := ha.2 (hm _ hd) ho
  have hother : ∃ z, beside g z e ∧ ¬ g.walk P x z := by
    rcases he with h|h
    · rw [h]
      exact ⟨_,Or.inr rfl,hw⟩
    · rw [h]
      exact ⟨_,Or.inl rfl,fun he' => hw (g.walk_symm he')⟩
  obtain ⟨z,hz,hn⟩ := hother
  obtain ⟨y,hy,hw'⟩ := (leaders ha).full z (incident hz hw)
  have hf' : g.walk (P ∪ F) x z := g.block_eq.mp
    ((component hf he).trans (component hf hz).symm)
  refine ⟨y,hy,?_,g.walk_trans hf' (g.lift_walk hw' subset_union_left),?_⟩
  · intro h
    subst y
    exact hn (g.walk_symm hw')
  · exact (lead_of_name hz hm).trans ((elect_iff.mp hy).2 z (g.walk_symm hw'))

/-- Only the initial cut needs its own positivity check. The later
zero-duration steps stay in the priority order. -/
theorem initial_positive [Fintype E] (ha : g.Progress P g.cost h) (hz : g.free ⊆ P)
    (hs : ∀ a ∈ report h P 0, Stable g ρ a.1) (hx : x ∈ elected g ρ P) :
    0 < gift g ρ (report h P 0) x := by
  cases ha with
  | done hh =>
    rw [vacant ρ hh] at hx
    exact False.elim (notMem_empty _ hx)
  | @tick _ _ i t k _ hn ht he _ htail =>
    have ht' : 0 < t := by
      apply lt_of_le_of_ne ht
      intro hz'
      rw [← hz',zero_mul] at he
      exact hn (g.walk_edge (hz ((g.in_free _).mpr he)))
    rw [report] at hs
    have hh := (history htail (s:=0+t) (ρ:=ρ)
      (fun a ha => hs a (List.mem_cons_of_mem _ ha)) ∅).roster
    rw [gift_tick,payNow,ite_eq_left hx]
    exact add_pos_of_nonneg_of_pos ((g.prize_balance hh).1 _) (by linarith)

end
end R65.Public
