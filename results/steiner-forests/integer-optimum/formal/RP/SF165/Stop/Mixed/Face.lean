import RP.SF165.Stop.Mixed.Reserve

/-! A two-seat recipient can cover its signed debit or pay the
longest active period. The latter replaces its ordinary net balance. -/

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

variable [DecidableEq D] [Fintype E] [QCode V] [QCode E] [QCode D]
variable (R : Round a Z b key L s₀ τ z)
include R


theorem low_share (ho : o ∈ book g T) (hc : nc g P F o = 2)
    (hw : weight g F o = 2) (hj : J ∈ kept g P F h T o) :
    (stage a z J).x + (stage a z J).D/2 ≤ fund a z o J + Cfg.σ := by
  have hm : mixed g P F (letter g o) := (by decide : 1<2).trans_eq hc.symm
  have hs := (Brief.separate_at a ho hm).mpr (hc.trans hw.symm)
  have ha := low_fund R hs hm (hw.trans_le (by decide)) hj (by norm_num : (0:ℚ) ≤ 1/2)
    (pair_cut a ho hc hw)
  linarith only [ha]

theorem low_net (ho : o ∈ book g T) (hc : nc g P F o = 2) (hj : J ∈ kept g P F h T o) :
    adj a z J ≤ (profile g P F h T o).per (fat g F o) (z (letter g o)).sendB + fund a z o J + Cfg.σ := by
  rw [Rate.Pair.per]
  by_cases hw : weight g F o = 2
  · simp only [fat,hw,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false]
    split
    next he =>
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at he
      have ha := whole_fund R ho hc hw hj he.2 he.1
      linarith only [ha]
    linarith only [low_share R ho hc hw hj,(R.bounds J).twice,(R.adjustment J).2.1]
  simp only [fat,decide_eq_true hw,ite_true]
  exact (adjust_cap R J).trans ((le_add_of_nonneg_right (fund_nn R o J)).trans
    (le_add_of_nonneg_right (by decide +kernel)))

theorem low_peak (ho : o ∈ book g T) (hc : nc g P F o = 2) (hj : J ∈ kept g P F h T o) :
    adj a z J + s₀ (letter g o)*activeTime a z J ≤
      Rate.peakR (s₀ (letter g o)) (Pricing.priority g P h (letter g o)) (fat g F o) (profile g P F h T o).half (stage a z J) + fund a z o J + Cfg.σ := by
  have hm : mixed g P F (letter g o) := (by decide : 1<2).trans_eq hc.symm
  have he : (if Pricing.priority g P h (letter g o) then 0 else (s₀ (letter g o))*(stage a z J).y) =
      (s₀ (letter g o))*(stage a z J).y := by
    split
    next hp => rw [no_overlap R ho hm hj hp,mul_zero]
    rfl
  have hn := (R.adjustment J).2.1
  rw [Rate.peakR,he,activeTime]
  by_cases hw : weight g F o = 2
  · simp only [fat,hw,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false]
    split
    · linarith only [hn,low_share R ho hc hw hj]
    next h₂ =>
      have hs := (Brief.separate_at a ho hm).mpr (hc.trans hw.symm)
      have hx := low_fund R hs hm (hw.trans_le (by decide)) hj zero_le_one
        (one_payee a ho hc hw (Bool.eq_false_iff.mpr h₂)).ge
      linarith only [hn,hx]
  simp only [fat,decide_eq_true hw,ite_true]
  have h₀ := confirmed R hm (at_low.mp hj).1 (first_hit a ho hj)
  linarith only [h₀,ticket_nn R o J,hn,le_max_left (stage a z J).c 0,
    show 0 ≤ Cfg.σ by decide +kernel]

theorem low_three (ho : o ∈ book g T) (hc : nc g P F o = 3)
    (hw : weight g F o = 3) (hj : J ∈ kept g P F h T o) :
    adj a z J ≤ fund a z o J + Cfg.σ := by
  have hm : mixed g P F (letter g o) := (by decide : 1<3).trans_eq hc.symm
  have hs := (Brief.separate_at a ho hm).mpr (hc.trans hw.symm)
  have ha := low_fund R hs hm hw.le hj (by norm_num : (0:ℚ) ≤ 2/3)
    (three_cut a ho hc hw).ge
  linarith only [ha,(R.bounds J).twice,(R.bounds J).D,(R.adjustment J).2.1]

end
end R65.Stop.Mixed
