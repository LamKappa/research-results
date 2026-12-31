import RP.SF165.Stop.Mixed.One
import RP.SF165.Stop.Mixed.Reserve

/-! The full receipt at a three-crossing, two-owner position with a
single actual crossing in the retained two-seat owner's tree. -/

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


theorem third_receipt (a : Season.Scene g P F h Y T)
    (ho : o ∈ book g T) (hc : nc g P F o = 2)
    (hw : weight g F o = 3) (hj : J ∈ kept g P F h T o)
    (hl : weight g (tree g P F J) o = 1) :
    finalMask g P F T J ∈ Rebate.pool g P F h T a.paths o ∧
    realUse a (finalMask g P F T J) = true ∧
    Rebate.cut g P F h T a.paths o = 1 := by
  have hm : mixed g P F (letter g o) := (by decide : 1<2).trans_eq hc.symm
  have hn : o ∉ allMixed g P F T := fun h =>
    (by decide : (2:ℕ) ≠ 3) (hc.symm.trans (((Brief.separate_at a ho hm).mp h).trans hw))
  obtain ⟨e,he,hv⟩ := one_label a ho hj hl
  obtain ⟨hJ,h₂,hh⟩ := at_low.mp hj
  refine ⟨mem_filter.mpr ⟨mem_univ _,⟨e,he,hv⟩,J,hh,Or.inl
    ⟨Or.inr ⟨hc,hw,hl,hJ⟩,hw.le,rfl,Or.inl h₂⟩⟩,
    decide_eq_true (Or.inr ⟨e,(mem_filter.mp he).1,hv⟩),?_⟩
  rw [Rebate.cut,ite_eq_right hn]

variable [DecidableEq D] [Fintype E] [QCode V] [QCode E] [QCode D]
variable (R : Round a Z b key L s₀ τ z)
include R


theorem third_fund (ho : o ∈ book g T) (hc : nc g P F o = 2)
    (hw : weight g F o = 3) (hj : J ∈ kept g P F h T o)
    (hl : weight g (tree g P F J) o = 1)
    (hs : (z (letter g o)).send = true) :
    adj a z J + Cfg.doc + Cfg.ex ≤ fund a z o J + Cfg.σ := by
  have hm : mixed g P F (letter g o) := (by decide : 1<2).trans_eq hc.symm
  have hi : letter g o ∈ g.labels P h := listed a.clock ho
  have hs' := (R.terms.money _ hi).authorize.2.2.2.2.2.2.1
  rw [hs,eq_comm,Bool.and_eq_true] at hs'
  obtain ⟨hj',he,hy⟩ := third_receipt a ho hc hw hj hl
  have hh := (at_low.mp hj).2.2
  have hu := confirmed R hm (at_low.mp hj).1 (first_hit a ho hj)
  have hp := (R.paid_head hh).notified_idle (notified R ho hm hj hs'.2)
  have ha := (R.adjustment J).2.1
  rw [ticket_eq hh hj',hy,mul_one] at hu
  simp only [stage,ite_eq_left hh,he] at hu ha
  linarith only [ha,hp,hu]

end
end R65.Stop.Mixed
