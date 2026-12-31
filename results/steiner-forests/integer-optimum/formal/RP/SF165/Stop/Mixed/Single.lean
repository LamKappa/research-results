import RP.SF165.Stop.Mixed.Third
import RP.SF165.Stop.Mixed.Resources

/-! C15 shared-position, final paragraph. If an untimely retained
owner shares a width-two receipt, the actual restriction is its final
label. Such a position hits a fixed pivot and is covered by the common
cutoff buffer. -/

namespace R65.Stop.Mixed
noncomputable section
open Finset R67 R67.Era R67.Era.Season R67.Era.Season.Scene R65.Ledger
open R67.Era.Season.Scene.Brief (mixed nc splitPart doublePart withinOwners waiting
  stranded realUse θ switchable)
open scoped Classical

variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E} {o : Occ V E}
    {U W J K C : Finset V} {i j : Mask D} {d : D} {e : E}
    [tune : Season.Precision] {a : Season.Scene g P F h Y T}
    {L : Supply.ListOf D} {s₀ : Mask D → ℚ} {τ : ℚ}
    {p : Finset V → D} {b : Finset V → Crown V}
    {key : Mask D → D} {Z : Finset (TrialID V E)} {z : Mask D → Rate.Action}
    {Q : Partition V}


theorem final_hit (a : Season.Scene g P F h Y T) (hj : Rebate.Hold g P F h T J) :
    ∃ d ∈ a.pivot J, finalMask g P F T J d ≠ 0 := by
  obtain ⟨r,hr,U,hu,_,h₂,he⟩ := Rebate.last a.clock hj
  have ht : timely g P F T a.cap J (finalMask g P F T J) :=
    ⟨r,hr,U,hu,he,h₂.trans_le (two_le.trans (a.low _))⟩
  have hx : J ∈ owners g P F (finalMask g P F T J) := by
    rw [proper_head a hj]; exact mem_singleton_self J
  exact (a.basis J).witness hx ht

theorem real_recipient (a : Season.Scene g P F h Y T)
    (hm : mixed g P F (letter g o)) (hs : o ∈ allMixed g P F T) (hi : i ∈ Rebate.pool g P F h T a.paths o) :
    ∃ J ∈ owners g P F (letter g o), Rebate.Hold g P F h T J ∧ i = finalMask g P F T J ∧
      ∃ d ∈ a.pivot J, letter g o d ≠ 0 := by
  obtain ⟨_,⟨e,he,hp⟩,J,hJ,ha|ha⟩ := mem_filter.mp hi
  · obtain ⟨_,_,rfl,_⟩ := ha
    obtain ⟨d,hd,hx⟩ := final_hit a hJ
    have hy := g.owned a.minimal a.routing (mem_filter.mp he).1
      (show a.paths e d ≠ 0 by rw [hp];exact hx)
    have hn := (last_iff.mp hx).1.symm.trans hy
    have hO := mem_image_of_mem (g.owner P F) he
    rw [crossing_owners a.clock a.minimal hs,←hn] at hO
    refine ⟨J,hO,hJ,rfl,d,hd,?_⟩
    have hz := true_projection a.clock a.minimal a.routing hs he
    rw [hp,←hn] at hz
    rw [←hz] at hx
    intro hzero
    change word g o.2 d = 0 at hzero
    simp [Net.isolate,hzero] at hx
  have hn : owners g P F (word g o.2)={J} := by
    rcases ha.2.2 with h₁ | h₂
    · exact h₁.2.1
    rw [h₂.1]
    exact proper_head a hJ
  exact (Brief.no_mix hn hm).elim

theorem own_entire (ho : o ∈ book g T) (hc : nc g P F o = 2)
    (hw : weight g F o = 2) (hk : Brief.foreign a K (letter g o)) (he : owners g P F (letter g o) = {J,K})
    (hn : ¬thin a o) :
    Rebate.cut g P F h T a.paths o = 1 := by
  have hm : mixed g P F (letter g o) := (by decide : 1<2).trans_eq hc.symm
  have hp := (Brief.pair_at a ho hm).mpr hw
  have hs := (pair_to_mixed hp).1
  have hh : Rebate.pool g P F h T a.paths o ⊆ {finalMask g P F T J} := by
    intro i hi
    obtain ⟨H,hH,hh,rfl,hx⟩ := real_recipient a hm hs hi
    rw [he,mem_insert,mem_singleton] at hH
    rcases hH with rfl|rfl
    · exact mem_singleton_self _
    have hl : a.cap H < count g P F o.1 H := lt_of_not_ge fun h =>
      hk.2 ⟨_,(at_book.mp ho).1,_,(at_book.mp ho).2,rfl,h⟩
    exact (hn ⟨fun h => hk.2 (h _ hk.1),H,hk.1,
      ⟨(two_le.trans (a.low _)).trans_lt hl,hh⟩,hx⟩).elim
  have hu : (Rebate.pool g P F h T a.paths o).card ≤ 1 :=
    (card_le_card hh).trans_eq (card_singleton _)
  rw [Rebate.cut,ite_eq_left hs,ite_eq_left hp,ite_eq_left hu]

end
end R65.Stop.Mixed
