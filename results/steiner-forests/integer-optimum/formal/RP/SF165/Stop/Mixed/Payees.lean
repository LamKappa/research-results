import RP.SF165.Stop.Mixed.Types

/-! A real crossing must carry the claimed label. The split denominator
counts only actual new-threshold payees. In particular a second seat
of an unretained owner does not absorb half a receipt. -/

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


theorem proper_head (a : Season.Scene g P F h Y T) (hj : Rebate.Hold g P F h T J) :
    owners g P F (finalMask g P F T J) = {J} :=
  last_private (Rebate.last a.clock hj)

theorem actual_label (a : Season.Scene g P F h Y T)
    (ho : o ∈ allMixed g P F T) (hj : J ∈ owners g P F (letter g o))
    (he : g.isolate P F J (letter g o) = finalMask g P F T J) :
    ∃ e ∈ g.crossingSet F (Net.tag o.2), a.paths e = finalMask g P F T J := by
  obtain ⟨e,he',heJ⟩ := mem_image.mp (Brief.owners_seen a (mem_filter.mp ho).1 hj)
  refine ⟨e,he',?_⟩
  rw [←true_projection a.clock a.minimal a.routing ho he',heJ]
  exact he

theorem low_paid (a : Season.Scene g P F h Y T)
    (ho : o ∈ allMixed g P F T) (hw : weight g F o ≤ 3) (hj : J ∈ kept g P F h T o) :
    finalMask g P F T J ∈ Rebate.pool g P F h T a.paths o ∧
      realUse a (finalMask g P F T J) = true := by
  obtain ⟨hr,hu⟩ := at_book.mp (mem_filter.mp ho).1
  obtain ⟨hj,he,hH⟩ := at_low.mp hj
  obtain ⟨e,hf,hp⟩ := actual_label a ho hj (two_rows a.clock hr hu hj he)
  exact ⟨mem_filter.mpr ⟨mem_univ _,⟨e,hf,hp⟩,J,hH,Or.inl ⟨Or.inl ho,hw,rfl,Or.inl he⟩⟩,
    decide_eq_true (Or.inr ⟨e,(mem_filter.mp hf).1,hp⟩)⟩

theorem high_paid (a : Season.Scene g P F h Y T)
    (ho : o ∈ allMixed g P F T) (hw : weight g F o = 2)
    (hj : J ∈ seniorAt g P F h T o) (hf : Rebate.Fav g P F h T J)
    (he : g.isolate P F J (letter g o) = finalMask g P F T J) :
    finalMask g P F T J ∈ Rebate.pool g P F h T a.paths o := by
  obtain ⟨hj,_,hH⟩ := at_high.mp hj
  exact mem_filter.mpr ⟨mem_univ _,actual_label a ho hj he,J,hH,Or.inl
    ⟨Or.inl ho,hw.trans_le (by decide),rfl,Or.inr ⟨hw,hf⟩⟩⟩

theorem payee_sub (a : Season.Scene g P F h Y T) (hm : mixed g P F (letter g o)) :
    Rebate.pool g P F h T a.paths o ⊆ ((owners g P F (letter g o)).filter
      (Rebate.Hold g P F h T)).image (finalMask g P F T) := by
  intro i hi
  obtain ⟨_,⟨e,he,hp⟩,J,hJ,ha|ha⟩ := mem_filter.mp hi
  · obtain ⟨hs,_,rfl,_⟩ := ha
    rcases hs with hs|hs
    case inr => exact mem_image.mpr ⟨J,mem_filter.mpr ⟨hs.2.2.2,hJ⟩,rfl⟩
    obtain ⟨d,hd⟩ := last_named (Rebate.last a.clock hJ)
    have hx := g.owned a.minimal a.routing (mem_filter.mp he).1
      (show a.paths e d≠0 by rw [hp];exact hd)
    have hn := (last_iff.mp hd).1.symm.trans hx
    have hy := mem_image_of_mem (g.owner P F) he
    rw [crossing_owners a.clock a.minimal hs,←hn] at hy
    exact mem_image.mpr ⟨J,mem_filter.mpr ⟨hy,hJ⟩,rfl⟩
  have hn : owners g P F (word g o.2)={J} := by
    rcases ha.2.2 with h₁ | h₂
    · exact h₁.2.1
    rw [h₂.1]
    exact proper_head a hJ
  exact (Brief.no_mix hn hm).elim

theorem one_payee (a : Season.Scene g P F h Y T) (ho : o ∈ book g T)
    (hc : nc g P F o = 2) (hw : weight g F o = 2)
    (hf : (profile g P F h T o).half = false) :
    Rebate.cut g P F h T a.paths o = 1 := by
  have hm : mixed g P F (letter g o) := (by decide : 1<2).trans_eq hc.symm
  have hp := (Brief.pair_at a ho hm).mpr hw
  have hi := (pair_to_mixed hp).1
  have he : (profile g P F h T o).kept + (profile g P F h T o).broad ≠ 2 := by
    simpa only [Rate.Pair.half,beq_eq_false_iff_ne] using hf
  have hu := (card_le_card (payee_sub a hm)).trans card_image_le
  rw [retained ho,card_union_of_disjoint disjoint_low_high] at hu
  have hr := counts (P:=P) (F:=F) (h:=h) ho
  dsimp only [profile] at he
  have hl : (Rebate.pool g P F h T a.paths o).card ≤ 1 := by omega
  rw [Rebate.cut,ite_eq_left hi,ite_eq_left hp,ite_eq_left hl]

theorem pair_cut (a : Season.Scene g P F h Y T) (ho : o ∈ book g T)
    (hc : nc g P F o = 2) (hw : weight g F o = 2) :
    (1:ℚ)/2 ≤ Rebate.cut g P F h T a.paths o := by
  have hm : mixed g P F (letter g o) := (by decide : 1<2).trans_eq hc.symm
  have hp := (Brief.pair_at a ho hm).mpr hw
  rw [Rebate.cut,ite_eq_left (pair_to_mixed hp).1,ite_eq_left hp]
  split <;> norm_num

theorem three_cut (a : Season.Scene g P F h Y T) (ho : o ∈ book g T)
    (hc : nc g P F o = 3) (hw : weight g F o = 3) :
    Rebate.cut g P F h T a.paths o = 2/3 := by
  have hm : mixed g P F (letter g o) := (by decide : 1<3).trans_eq hc.symm
  have hs := (Brief.separate_at a ho hm).mpr (hc.trans hw.symm)
  have hn := mt (Brief.pair_at a ho hm).mp (show weight g F o ≠ 2 by omega)
  rw [Rebate.cut,ite_eq_left hs,ite_eq_right hn]

end
end R65.Stop.Mixed
