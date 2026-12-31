import RP.SF165.Stop.Mixed.ManySum

/-! Two-owner unknown labels. One specified untimely owner has no
debit, while the other owner may have its own signed adjustment. -/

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


def debit (a : Season.Scene g P F h Y T) (p : Finset V → D) (z : Mask D → Rate.Action)
    (o : Occ V E) (J : Finset V) :=
  tax a p o J + closePair g P F o.1 (adj a z) J

theorem no_debit (ho : o ∈ book g T) (hk : Brief.foreign a J (letter g o)) :
    debit a p z o J = 0 := by
  have hh := late_zero (z:=z) (p:=p) hk ho
  rw [debit,hh.1,hh.2,add_zero]

theorem missing_pair (ho : o ∈ book g T) (hc : nc g P F o = 2)
    (hk : ¬a.known (letter g o)) :
    ∃ J K, J ≠ K ∧ owners g P F (letter g o) = {J,K} ∧ Brief.foreign a K (letter g o) := by
  obtain ⟨J,K,hne,he⟩ := card_eq_two.mp
    (show (owners g P F (letter g o)).card = 2 from hc)
  obtain ⟨H,hH⟩ := (Brief.indistinct a ho hk).2.2
  have hh := hH.1
  rw [he,mem_insert,mem_singleton] at hh
  rcases hh with hj|hj
  · exact ⟨K,J,hne.symm,he.trans (pair_comm ..),hj ▸ hH⟩
  exact ⟨J,K,hne,he,hj ▸ hH⟩

theorem one_debit (ho : o ∈ book g T) (hne : J ≠ K)
    (he : owners g P F (letter g o) = {J,K}) (hk : Brief.foreign a K (letter g o)) :
    totalDue a p z o = debit a p z o J := by
  have hu : ¬a.known (letter g o) := fun hh => hk.2 (hh _ hk.1)
  have hn : ¬a.normal o.1 o.2 := (Brief.indistinct a ho hu).1
  have ht := late_zero (p:=p) (z:=z) hk ho
  rw [totalDue,cost,ite_eq_right hn,nearDue,he,sum_pair hne,sum_pair hne,ht.1,ht.2,
    add_zero,add_zero,debit]

theorem broad_empty (hs : J ∈ seniorAt g P F h T o) : debit a p z o J = 0 := by
  obtain ⟨_,h₁,h₂⟩ := at_high.mp hs
  simp [debit,tax,closePair,h₁.ne',h₂]

theorem free_empty (hf : J ∈ unheld g P F h T o) :
    debit a p z o J = tax a p o J := by
  simp [debit,closePair,(adjust_off (a:=a) (z:=z) (at_free.mp hf).2).1]

theorem retained_debit (hj : J ∈ kept g P F h T o) :
    debit a p z o J ≤ Cfg.doc + adj a z J := by
  have hh := (at_low.mp hj).2
  rw [debit,tax,closePair,ite_eq_left hh.2,ite_eq_left hh.1]
  apply add_le_add _ le_rfl
  split
  · exact le_rfl
  decide +kernel

variable [DecidableEq D] [Fintype E] [QCode V] [QCode E] [QCode D]
variable (R : Round a Z b key L s₀ τ z)
include R


theorem joint_fund (_ho : o ∈ book g T) (hj : J ∈ owners g P F (letter g o)) :
    fund a z o J + (∑ J, deposit a z o J) ≤ receipts a z o :=
  (add_le_add (single_le_sum (f:=fund a z o) (fun _ _ => fund_nn R o _) hj)
    le_rfl).trans (collect R o)

theorem covered_tax (ho : o ∈ book g T) (hm : mixed g P F (letter g o))
    (hj : J ∈ owners g P F (letter g o)) :
    debit a p z o J ≤ fund a z o J + Cfg.doc + Cfg.K * Pricing.fraction g P h (letter g o) := by
  have hi : letter g o ∈ g.labels P h := listed a.clock ho
  have hf := mul_nonneg (show 0 ≤ Cfg.K by decide +kernel)
    (R.terms.money _ hi).valid.bounds.2.2.1
  have h₀ : 0 ≤ Cfg.doc := by decide +kernel
  rcases (Brief.owner_here ho hj).eq_or_lt with he|he
  · by_cases hu : Rebate.Hold g P F h T J
    · have hh := at_low.mpr ⟨hj,he.symm,hu⟩
      linarith only [fund_nn R o J,retained_debit (a:=a) (z:=z) (p:=p) hh,
        adjust_scaled R ho hm hh]
    have hh := at_free.mpr ⟨hj,hu⟩
    rw [free_empty hh]
    linarith only [free_paid R (p:=p) ho hm hh,hf,h₀]
  by_cases hu : Rebate.Hold g P F h T J
  · rw [broad_empty (at_high.mpr ⟨hj,he,hu⟩)]
    linarith only [fund_nn R o J,hf,h₀]
  have hh := at_free.mpr ⟨hj,hu⟩
  rw [free_empty hh]
  linarith only [free_paid R (p:=p) ho hm hh,hf,h₀]

theorem offset (ho : o ∈ book g T) (hm : mixed g P F (letter g o))
    (hj : J ∈ owners g P F (letter g o)) (hk : ¬a.known (letter g o)) (ht : timely g P F T a.cap J (letter g o))
    (hx : J ∉ kept g P F h T o) :
    debit a p z o J + Cfg.ex ≤ fund a z o J + buffer a o := by
  by_cases hs : Rebate.Hold g P F h T J
  · have h₂ := lt_of_le_of_ne (Brief.owner_here ho hj)
      (fun he => hx (at_low.mpr ⟨hj,he.symm,hs⟩))
    have hh : thin a o := ⟨hk,J,hj,⟨h₂,hs⟩,(a.basis J).witness hj ht⟩
    rw [broad_empty (at_high.mpr ⟨hj,h₂,hs⟩),buffer,ite_eq_left hh,zero_add]
    exact (show Cfg.ex ≤ 1 by decide +kernel).trans (le_add_of_nonneg_left (fund_nn R o J))
  have hf := at_free.mpr ⟨hj,hs⟩
  rw [free_empty hf]
  exact ((add_le_add (free_tax hf) le_rfl).trans
    ((by decide +kernel : Cfg.due+Cfg.ex ≤ Cfg.d).trans (idle_free R hm hf ht))).trans
      (le_add_of_nonneg_right (buffer_nn a o))

omit R [DecidableEq D] [Fintype E] [QCode V] [QCode E] [QCode D] in
theorem pair_offer {n : ℕ} (plan : Rails.Schedule a p n) (_ho : o ∈ book g T) (hc : nc g P F o = 2)
    (hk : ¬a.known (letter g o)) :
    (output a L s₀ z plan) o =
      Rate.paired (s₀ (letter g o)) (Pricing.fraction g P h (letter g o)) (fat g F o) (z (letter g o)).toBody - (z (letter g o)).N + outside a s₀ z plan o +
      leftover g F o + receipts a z o + buffer a o + 10*Cfg.σ := by
  have hm : mixed g P F (letter g o) := (by decide : 1<2).trans_eq hc.symm
  rw [scheduled,pair_base hc,bill_unknown hm hk]
  ring

end
end R65.Stop.Mixed
