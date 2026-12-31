import RP.SF165.Stop.Mixed.Collection
import RP.SF165.Stop.Mixed.Payees
import RP.SF165.Stop.Mixed.ClockFit

/-! Signed two-seat correction and the C17 single-payee reserve. The
boolean used to carry the notice survives even on an absent source.
A missing destination uses its stipulated idle plan. -/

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


theorem adjust_cap (J : Finset V) : adj a z J ≤ Cfg.K :=
  (R.adjustment J).2.1.trans (R.adjustment J).2.2

theorem spend_cap (hj : Rebate.Hold g P F h T J) :
    Rate.spend (adj a z J) ≤ Rate.bonusMax :=
  (Rate.spend_mono (R.adjustment J).2.1).trans (R.permit hj).spend_le

theorem adjust_scaled (ho : o ∈ book g T) (hm : mixed g P F (letter g o))
    (hj : J ∈ kept g P F h T o) : adj a z J ≤ Cfg.K * Pricing.fraction g P h (letter g o) :=
  (mul_le_mul_of_nonneg_right (R.bounds J).upper
    (Brief.theta_range a (classical_hold (at_low.mp hj).2.2)).1.le).trans
    (mul_le_mul_of_nonneg_left (time_cap a ho hm hj) (by decide +kernel))

theorem no_overlap (ho : o ∈ book g T) (hm : mixed g P F (letter g o))
    (hj : J ∈ kept g P F h T o) (hp : Pricing.priority g P h (letter g o) = true) :
    (stage a z J).y = 0 :=
  (R.ordinary (at_low.mp hj).2.2 (low_ordinary a ho hm hj hp)).ordinary.1

theorem notified (ho : o ∈ book g T) (hm : mixed g P F (letter g o))
    (hj : J ∈ kept g P F h T o) (hs : (z (letter g o)).sendB = true) :
    (z (finalMask g P F T J)).notify = true :=
  (R.terms.compatible _ (listed a.clock ho) _
    (last_posted a.clock (Rebate.last a.clock (at_low.mp hj).2.2))
    (.inr (.inl (linked a ho hm hj)))).1 hs

theorem transfer (hj : Rebate.Hold g P F h T J) :
    (stage a z J).D ≤ Cfg.r * (z (finalMask g P F T J)).v + Cfg.σ := by
  let i := finalMask g P F T J
  have hp := R.paid_head hj
  simp only [stage,ite_eq_left hj]
  cases hm : missing L i
  · exact hp.receive hm _
  rw [hp.absent hm]
  exact add_nonneg (mul_nonneg Cfg.r_pos.le
    (v_nn R (last_posted a.clock (Rebate.last a.clock hj)))) (by decide +kernel)

omit R [DecidableEq D] [Fintype E] [QCode V] [QCode E] [QCode D] in
theorem ticket_eq (hj : Rebate.Hold g P F h T J)
    (he : finalMask g P F T J ∈ Rebate.pool g P F h T a.paths o) :
    ticket a z o J = Cfg.r * (z (finalMask g P F T J)).v * Rebate.cut g P F h T a.paths o := by
  rw [ticket,ite_eq_left hj,voucher,ite_eq_left he]

theorem tick {q : ℚ} (hj : Rebate.Hold g P F h T J)
    (he : finalMask g P F T J ∈ Rebate.pool g P F h T a.paths o)
    (hq : 0 ≤ q) (hc : q ≤ Rebate.cut g P F h T a.paths o) :
    (stage a z J).D*q ≤ ticket a z o J + Cfg.σ := by
  have ht := mul_le_mul_of_nonneg_right (transfer R hj) hq
  have h₁ := mul_le_mul_of_nonneg_left hc (mul_nonneg Cfg.r_pos.le
    (v_nn R (last_posted a.clock (Rebate.last a.clock hj))))
  have h₂ := mul_le_mul_of_nonneg_left
    (hc.trans (Rebate.at_tilt ..).2) (show 0 ≤ Cfg.σ by decide +kernel)
  rw [ticket_eq hj he]
  linarith only [ht,h₁,h₂]

theorem low_fund {q : ℚ} (ho : o ∈ allMixed g P F T) (hm : mixed g P F (letter g o))
    (hw : weight g F o ≤ 3) (hj : J ∈ kept g P F h T o)
    (hq : 0 ≤ q) (hc : q ≤ Rebate.cut g P F h T a.paths o) :
    (stage a z J).x + (stage a z J).D*q ≤ fund a z o J + Cfg.σ := by
  have hh := (mem_filter.mp ho).1
  have hi := (low_paid a ho hw hj).1
  have hu := confirmed R hm (at_low.mp hj).1 (first_hit a hh hj)
  linarith only [hu,tick R (at_low.mp hj).2.2 hi hq hc]

theorem whole_fund (ho : o ∈ book g T) (hc : nc g P F o = 2)
    (hw : weight g F o = 2) (hj : J ∈ kept g P F h T o)
    (hf : (profile g P F h T o).half = false)
    (hs : (z (letter g o)).sendB = true) :
    adj a z J + Cfg.doc + Cfg.ex ≤ fund a z o J + Cfg.σ := by
  have hm : mixed g P F (letter g o) := (by decide : 1<2).trans_eq hc.symm
  have h₁ := (Brief.separate_at a ho hm).mpr (hc.trans hw.symm)
  obtain ⟨hi,he⟩ := low_paid a h₁ (hw.trans_le (by decide)) hj
  have hh := (at_low.mp hj).2.2
  have hu := confirmed R hm (at_low.mp hj).1 (first_hit a ho hj)
  have hp := (R.paid_head hh).notified_idle (notified R ho hm hj hs)
  have ha := (R.adjustment J).2.1
  rw [ticket_eq hh hi,one_payee a ho hc hw hf,mul_one] at hu
  simp only [stage,ite_eq_left hh,he] at hu ha
  linarith only [ha,hp,hu]

end
end R65.Stop.Mixed
