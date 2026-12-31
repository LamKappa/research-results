import RP.SF165.Stop.Mixed.Paired
import RP.SF165.Stop.Mixed.Face
import RP.SF165.Stop.Mixed.High
import RP.SF165.Stop.Mixed.Resources

/-! A single per-occurrence maximum. The chosen longest availability
uses the very same participant's signed reservation as its baseline. -/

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


def blockCharge (a : Season.Scene g P F h Y T) (z : Mask D → Rate.Action)
    (o : Occ V E) (J : Finset V) :=
  if J ∈ kept g P F h T o then (profile g P F h T o).per (fat g F o) (z (letter g o)).sendB - adj a z J
  else if J ∈ seniorAt g P F h T o then Rate.bonusMax - Rate.spend (adj a z J)
  else -Cfg.d

def surplus (a : Season.Scene g P F h Y T) (z : Mask D → Rate.Action)
    (o : Occ V E) (J : Finset V) :=
  blockCharge a z o J + fund a z o J + Cfg.σ

theorem senior_amount (hj : J ∈ seniorAt g P F h T o) :
    blockCharge a z o J = Rate.bonusMax - Rate.spend (adj a z J) := by
  rw [blockCharge,ite_eq_right (disjoint_right.mp disjoint_low_high hj),ite_eq_left hj]

theorem free_amount (hj : J ∈ unheld g P F h T o) : blockCharge a z o J = -Cfg.d := by
  have hn := (at_free.mp hj).2
  exact (ite_eq_right (fun h => hn (at_low.mp h).2.2)).trans
    (ite_eq_right (fun h => hn (at_high.mp h).2.2))

omit tune in
theorem participant (ho : o ∈ book g T) (hj : J ∈ owners g P F (letter g o)) :
    J ∈ kept g P F h T o ∨ J ∈ seniorAt g P F h T o ∨ J ∈ unheld g P F h T o := by
  by_cases hh : Rebate.Hold g P F h T J
  · have hs : J ∈ (owners g P F (letter g o)).filter (Rebate.Hold g P F h T) :=
      mem_filter.mpr ⟨hj,hh⟩
    rw [retained ho,mem_union] at hs
    exact hs.imp_right Or.inl
  exact .inr (.inr (at_free.mpr ⟨hj,hh⟩))

variable [DecidableEq D] [Fintype E] [QCode V] [QCode E] [QCode D]
variable (R : Round a Z b key L s₀ τ z)
include R


theorem surplus_nn (ho : o ∈ book g T) (hc : nc g P F o = 2)
    (hk : a.known (letter g o)) (J : Finset V) (hj : J ∈ owners g P F (letter g o)) :
    0 ≤ surplus a z o J := by
  have hm : mixed g P F (letter g o) := (by decide : 1<2).trans_eq hc.symm
  have hσ := (show 0 ≤ Cfg.σ by decide +kernel)
  rw [surplus]
  rcases participant (h:=h) ho hj with h|h|h
  · rw [blockCharge,ite_eq_left h]
    linarith only [low_net R ho hc h]
  · rw [senior_amount h]
    linarith only [spend_cap R (at_high.mp h).2.2,fund_nn R o J,hσ]
  rw [free_amount h]
  linarith only [idle_free R hm h (hk J hj),hσ]

theorem peak_position (ho : o ∈ book g T) (hc : nc g P F o = 2)
    (hk : a.known (letter g o)) (hj : J ∈ owners g P F (letter g o)) :
    s₀ (letter g o)*activeTime a z J ≤ room g P F h T s₀ z o + surplus a z o J := by
  rcases participant (h:=h) ho hj with h|h|h
  · have hh := R.permit (at_low.mp h).2.2
    have h₁ := (quotes R ho hc hh default_ok).2.1
      (card_pos.mpr (show (kept g P F _ T o).Nonempty from ⟨J,h⟩)).ne'
    rw [surplus,blockCharge,ite_eq_left h]
    linarith only [h₁,low_peak R ho hc h]
  · have hh := R.permit (at_high.mp h).2.2
    have h₁ := (quotes R ho hc default_ok hh).2.2.1
      (card_pos.mpr (show (seniorAt g P F _ T o).Nonempty from ⟨J,h⟩)).ne'
    rw [surplus,senior_amount h]
    linarith only [h₁,high_peak R ho hc hk h]
  have h₁ := (quotes R ho hc default_ok default_ok).2.2.2.1
    (by rw [(counts_valid a ho hc).2];exact (card_pos.mpr ⟨J,h⟩).ne')
  have ht : activeTime a z J = Cfg.d := by
    simp [activeTime,stage,(at_free.mp h).2,offPlan,Rate.idle]
  rw [ht]
  exact h₁.trans (le_add_of_nonneg_right (surplus_nn R ho hc hk _ hj))

theorem peak_bound (ho : o ∈ book g T) (hc : nc g P F o = 2)
    (hk : a.known (letter g o)) :
    s₀ (letter g o)*largest g P F (activeTime a z) (letter g o) ≤ room g P F h T s₀ z o +
      ∑ J ∈ owners g P F (letter g o),surplus a z o J := by
  have hs := surplus_nn R ho hc hk
  have hh : largest g P F (activeTime a z) (letter g o) ∈ insert 0 ((owners g P F (letter g o)).image (activeTime a z)) :=
    max'_mem .. 
  rcases mem_insert.mp hh with h|h
  · rw [h,mul_zero]
    exact add_nonneg (room_nn R ho hc) (sum_nonneg hs)
  obtain ⟨J,hj,he⟩ := mem_image.mp h
  rw [←he]
  exact (peak_position R ho hc hk hj).trans (add_le_add le_rfl
    (single_le_sum (f:=surplus a z o) hs hj))

end
end R65.Stop.Mixed
