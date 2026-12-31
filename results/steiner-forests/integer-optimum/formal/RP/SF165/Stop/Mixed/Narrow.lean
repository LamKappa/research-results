import RP.SF165.Stop.Mixed.Single
import RP.SF165.Stop.Mixed.Foreign
import RP.SF165.Stop.Mixed.Face

/-! Unknown two-owner pairs with precisely two crossings. A second
untimely side is itself stranded. Otherwise the true notice, the
single eligible recipient, or the explicitly funded shared exception
provides the needed excess. -/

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


omit tune in
theorem pair_holders (he : owners g P F (letter g o) = {J,K}) :
    J ∈ owners g P F (letter g o) ∧ K ∈ owners g P F (letter g o) := by simp [he]

variable [DecidableEq D] [Fintype E] [QCode V] [QCode E] [QCode D]
variable (R : Round a Z b key L s₀ τ z)
include R


theorem send_notice (ho : o ∈ book g T) (hs : (z (letter g o)).send = true) :
    (z (letter g o)).sendB = true := by
  have hi : letter g o ∈ g.labels P h := listed a.clock ho
  have hh := (R.terms.money _ hi).authorize.2.2.2.2.2.2.1
  rw [hs,eq_comm,Bool.and_eq_true] at hh
  exact hh.2

theorem deposit_both (ho : o ∈ book g T) (hne : J ≠ K) (hj : stranded a J o)
    (hk : stranded a K o) : (1-(z (letter g o)).hazard) + (1-(z (letter g o)).hazard) ≤ ∑ J, deposit a z o J := by
  have hb := sum_le_sum_of_subset_of_nonneg (f:=deposit a z o) (subset_univ ({J,K}:Finset _))
    (fun _ _ _ => deposit_nn R ho _)
  rw [sum_pair hne,deposit,deposit,waiting,waiting,ite_eq_left hj,ite_eq_left hk,mul_one] at hb
  exact hb

theorem narrow_low (ho : o ∈ book g T) (hc : nc g P F o = 2) (hw : weight g F o = 2)
    (he : owners g P F (letter g o) = {J,K}) (hk : Brief.foreign a K (letter g o)) (hj : J ∈ kept g P F h T o) :
    debit a p z o J + (if (z (letter g o)).send then Cfg.ex else -Cfg.doc) ≤ fund a z o J + buffer a o + Cfg.σ := by
  have hh := low_share R ho hc hw hj
  have hx := retained_debit (a:=a) (p:=p) (z:=z) hj
  have hy : adj a z J ≤ fund a z o J + Cfg.σ := by
    linarith only [hh,(R.adjustment J).2.1,(R.bounds J).twice]
  split
  next hs =>
    by_cases hn : thin a o
    · rw [buffer,ite_eq_left hn]
      linarith only [hx,hy,show Cfg.doc+Cfg.ex ≤ 1 by decide +kernel]
    have hm : mixed g P F (letter g o) := (by decide : 1<2).trans_eq hc.symm
    have hm₀ := (Brief.separate_at a ho hm).mpr (hc.trans hw.symm)
    obtain ⟨hl,h₁⟩ := low_paid a hm₀ (hw.trans_le (by decide)) hj
    have hc' := (at_low.mp hj).2.2
    have hu := confirmed R hm (at_low.mp hj).1 (first_hit a ho hj)
    have hp := (R.paid_head hc').notified_idle (notified R ho hm hj (send_notice R ho hs))
    have ha := (R.adjustment J).2.1
    rw [ticket_eq hc' hl,own_entire ho hc hw hk he hn,mul_one] at hu
    simp only [stage,ite_eq_left hc',h₁] at hu ha
    linarith only [ha,hp,hu,hx,buffer_nn a o]
  linarith only [hx,hy,buffer_nn a o]

theorem narrow_allowance (ho : o ∈ book g T) (hc : nc g P F o = 2) (hw : weight g F o = 2)
    (hne : J ≠ K) (he : owners g P F (letter g o) = {J,K})
    (hk : Brief.foreign a K (letter g o)) :
    debit a p z o J + (if (z (letter g o)).send then Cfg.ex else -Cfg.doc) + (1-(z (letter g o)).hazard) ≤
      receipts a z o + buffer a o + Cfg.σ := by
  have hJ := (pair_holders he).1
  have hm : mixed g P F (letter g o) := (by decide : 1<2).trans_eq hc.symm
  have hu : ¬a.known (letter g o) := fun h => hk.2 (h _ hk.1)
  have ha := hc.trans hw.symm
  have hK : stranded a K o := ⟨hk,hm,Brief.many_owners a ho hm hk.1 ha⟩
  have hz := (show 0 ≤ Cfg.σ by decide +kernel)
  by_cases ht : timely g P F T a.cap J (letter g o)
  · have hb : debit a p z o J + (if (z (letter g o)).send then Cfg.ex else -Cfg.doc) ≤
        fund a z o J + buffer a o + Cfg.σ := by
      by_cases hj : J ∈ kept g P F h T o
      · exact narrow_low R ho hc hw he hk hj
      have hy := offset R (p:=p) ho hm hJ hu ht hj
      split
      · exact hy.trans (le_add_of_nonneg_right hz)
      linarith only [hy,hz,show 0 ≤ Cfg.doc + Cfg.ex by decide +kernel]
    linarith only [hb,joint_fund R ho hJ,deposit_one R ho hK]
  have hf : Brief.foreign a J (letter g o) := ⟨hJ,ht⟩
  have hJ' : stranded a J o := ⟨hf,hm,Brief.many_owners a ho hm hJ ha⟩
  have hh := deposit_both R ho hne hJ' hK
  have hi : letter g o ∈ g.labels P h := listed a.clock ho
  have he' := (R.terms.money _ hi).authorize.2.2.1
  have hs : (if (z (letter g o)).send then Cfg.ex else -Cfg.doc) ≤ 1-Cfg.Q := by split <;> decide +kernel
  rw [no_debit ho hf]
  linarith only [hh,hz,hs,he',fund_nn R o J,joint_fund R ho hJ,buffer_nn a o]

theorem narrow {n : ℕ} (plan : Rails.Schedule a p n) (ho : o ∈ book g T) (hc : nc g P F o = 2)
    (hw : weight g F o = 2) (hk : ¬a.known (letter g o)) :
    totalDue a p z o ≤ (output a L s₀ z plan) o := by
  obtain ⟨J,K,hne,he,hK⟩ := missing_pair ho hc hk
  have hi : letter g o ∈ g.labels P h := listed a.clock ho
  have ha := (R.terms.money _ hi).unknown_pair
  have hb := narrow_allowance R (p:=p) ho hc hw hne he hK
  rw [one_debit ho hne he hK,pair_offer plan ho hc hk,fat,
    decide_eq_false (not_not.mpr hw),leftover,ite_eq_left hw]
  linarith only [ha,hb,outside_nn R plan ho,(show 0 ≤ Cfg.σ by decide +kernel)]

end
end R65.Stop.Mixed
