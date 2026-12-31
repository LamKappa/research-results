import RP.SF165.Stop.Mixed.ManySum
import RP.SF165.Stop.Mixed.Face

/-! Three owners with three crossings have one crossing each. Actual
receipts of two thirds suffice for their signed corrections. They do
not replace the independent irregular speaker payment. -/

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


theorem triple_net (ho : o ∈ book g T) (hc : nc g P F o = 3)
    (hw : weight g F o = 3) :
    (∑ J ∈ kept g P F h T o, (adj a z J - fund a z o J)) ≤ 3*Cfg.σ := by
  have hh (J) (hj : J ∈ kept g P F h T o) :
      adj a z J - fund a z o J ≤ Cfg.σ :=
    sub_le_iff_le_add'.mpr (low_three R ho hc hw hj)
  have ht := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast
    ((held_bound (h:=h) (T:=T)).trans_eq hc)) (by decide +kernel))

theorem three_enough {n : ℕ} (plan : Rails.Schedule a p n) (ho : o ∈ book g T) (hc : nc g P F o = 3)
    (hw : weight g F o = 3) :
    totalDue a p z o ≤ (output a L s₀ z plan) o := by
  have hm : mixed g P F (letter g o) := (by decide : 1 < 3).trans_eq hc.symm
  obtain ⟨hu,hv⟩ := three_quote R ho hc hw
  have hσ : 0 ≤ Cfg.σ := by decide +kernel
  have hb := triple_net R ho hc hw
  rw [scheduled]
  by_cases hk : a.known (letter g o)
  · rw [bill_known hm hk]
    linarith only [hu,hσ,hb,live_charge R plan ho hm,buffer_nn a o]
  rw [bill_unknown hm hk]
  have hn : ¬a.normal o.1 o.2 := (Brief.indistinct a ho hk).1
  have hi : letter g o ∈ g.labels P h := listed a.clock ho
  have he := (sub_le_sub le_rfl (R.terms.money _ hi).authorize.2.2.1).trans
    (awaiting R ho hm (hc.trans hw.symm) hk)
  linarith only [hv,hσ,hb,irregular R (p:=p) ho hm hn,he,buffer_nn a o,outside_nn R plan ho]

theorem many_enough {n : ℕ} (plan : Rails.Schedule a p n) (ho : o ∈ book g T) (hc : 3 ≤ nc g P F o) :
    totalDue a p z o ≤ (output a L s₀ z plan) o := by
  have he := Brief.size_of_owners a ho
  rcases (hc.trans he).eq_or_lt with hw|hw
  · exact three_enough R plan ho (by omega) hw.symm
  exact wide_enough R plan ho hc hw

end
end R65.Stop.Mixed
