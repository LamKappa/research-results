import RP.SF165.Stop.Mixed.Narrow

/-! Width at least three in the unknown two-owner branch. Look at
which side actually owns the sole crossing. A wider physical purchase
uses the spare width and no speculative receipt. -/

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


theorem wide_send (ho : o ∈ book g T) (hc : nc g P F o = 2)
    (hw : weight g F o = 3) (hk : ¬a.known (letter g o)) (hj : J ∈ owners g P F (letter g o))
    (ht : timely g P F T a.cap J (letter g o)) (hl : weight g (tree g P F J) o = 1)
    (hs : (z (letter g o)).send = true) :
    debit a p z o J ≤ fund a z o J + buffer a o + Cfg.σ := by
  have hm : mixed g P F (letter g o) := (by decide : 1<2).trans_eq hc.symm
  have he : 0 ≤ Cfg.ex := by decide +kernel
  by_cases hh : J ∈ kept g P F h T o
  · linarith only [retained_debit (a:=a) (p:=p) (z:=z) hh,
      third_fund R ho hc hw hh hl hs,buffer_nn a o,he]
  linarith only [offset R (p:=p) ho hm hj hk ht hh,he,(show 0 ≤ Cfg.σ by decide +kernel)]

theorem standby (ho : o ∈ book g T) (hm : mixed g P F (letter g o))
    (hw : weight g F o = 3) (hne : J ≠ K)
    (hj : Brief.foreign a J (letter g o)) (hk : Brief.foreign a K (letter g o)) :
    1-Cfg.Q ≤ receipts a z o := by
  have hh := Brief.different_trees (b:=o) (F:=F) (g:=g) (P:=P) hne
  have hj' := Brief.at_forest a ho hj.1
  have hk' := Brief.at_forest a ho hk.1
  have hi : ∃ H,stranded a H o := by
    by_cases he : weight g (tree g P F J) o = 1
    · exact ⟨J,hj,hm,he⟩
    exact ⟨K,hk,hm,by omega⟩
  obtain ⟨H,hH⟩ := hi
  linarith only [deposit_low R ho hH,joint_fund R ho hj.1,fund_nn R o J]

set_option maxHeartbeats 600000 in
theorem wide {n : ℕ} (plan : Rails.Schedule a p n) (ho : o ∈ book g T) (hc : nc g P F o = 2)
    (hw : 3 ≤ weight g F o) (hk : ¬a.known (letter g o)) :
    totalDue a p z o ≤ (output a L s₀ z plan) o := by
  obtain ⟨J,K,hne,he,hK⟩ := missing_pair ho hc hk
  have hi : letter g o ∈ g.labels P h := listed a.clock ho
  have hm : mixed g P F (letter g o) := (by decide : 1<2).trans_eq hc.symm
  have hJ := (pair_holders he).1
  obtain ⟨h₀,h₁,h₂⟩ := (R.terms.money _ hi).unknown_wide
  have hσ := (show 0 ≤ Cfg.σ by decide +kernel)
  have hbuf := buffer_nn a o
  have hx := outside_nn R plan ho
  have hh := covered_tax R (p:=p) ho hm hJ
  have hu := single_fund R ho hJ
  have hfee : 0 ≤ leftover g F o := leftover_nn a ho hm
  rw [one_debit ho hne he hK,pair_offer plan ho hc hk,fat,decide_eq_true
    (show weight g F o ≠ 2 by omega)]
  rcases hw.eq_or_lt with hw|hw
  · by_cases ht : timely g P F T a.cap J (letter g o)
    · have hg := relief R plan ho hk hJ ht
      by_cases h₃ : weight g (tree g P F K) o = 1
      · have ha : stranded a K o := ⟨hK,hm,h₃⟩
        linarith only [h₁,hg,hh,joint_fund R ho hJ,deposit_low R ho ha,hfee,hbuf,hσ]
      have hf := Brief.different_trees (b:=o) (F:=F) (g:=g) (P:=P) hne
      have hj' := Brief.at_forest a ho hJ
      have hk' := Brief.at_forest a ho hK.1
      have hl : weight g (tree g P F J) o = 1 := by omega
      split at h₂
      next hs =>
        have hd := wide_send R (p:=p) ho hc hw.symm hk hJ ht hl hs
        linarith only [h₂,hg,hu,hd,hfee,hσ]
      linarith only [h₂,hg,hu,hh,hfee,hbuf,hσ]
    have hJ' : Brief.foreign a J (letter g o) := ⟨hJ,ht⟩
    rw [no_debit ho hJ']
    linarith only [h₀,hx,hfee,hbuf,hσ,standby R ho hm hw.symm hne hJ' hK]
  have hv := (R.terms.money _ hi).valid.bounds.2.2.2
  have hz := mul_le_mul_of_nonneg_left hv (show 0 ≤ Cfg.K by decide +kernel)
  linarith only [h₀,hx,hbuf,hσ,hh,hu,hz,enough_crossings hw]

theorem unknown {n : ℕ} (plan : Rails.Schedule a p n) (ho : o ∈ book g T) (hc : nc g P F o = 2)
    (hk : ¬a.known (letter g o)) : totalDue a p z o ≤ (output a L s₀ z plan) o := by
  have hw := hc.ge.trans (Brief.size_of_owners a ho)
  rcases hw.eq_or_lt with he|he
  · exact narrow R plan ho hc he.symm hk
  exact wide R plan ho hc he hk

end
end R65.Stop.Mixed
