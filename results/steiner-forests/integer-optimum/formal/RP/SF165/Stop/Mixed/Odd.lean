import RP.SF165.Stop.Mixed.Paired
import RP.SF165.Stop.Mixed.Face
import RP.SF165.Stop.Mixed.ManySum

/-! In the irregular branch, use the priority fraction when both
two-seat owners are retained on a wider crossing. When the second
group is not requested one unretained last-name rail is absent. -/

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


def irregularCharge (g : Net V E D) (P F : Finset E) (h : History E)
    (T : Finset (Era V E)) (z : Mask D → Rate.Action) (o : Occ V E) :=
  if fat g F o && (profile g P F h T o).kept == 2 then 2*Cfg.K * Pricing.fraction g P h (letter g o)
  else (profile g P F h T o).kept*(profile g P F h T o).per (fat g F o) (z (letter g o)).sendB

variable [DecidableEq D] [Fintype E] [QCode V] [QCode E] [QCode D]
variable (R : Round a Z b key L s₀ τ z)
include R


theorem corrections (ho : o ∈ book g T) (hc : nc g P F o = 2) :
    (∑ J ∈ kept g P F h T o,adj a z J) ≤ irregularCharge g P F h T z o + (∑ J ∈ kept g P F h T o, fund a z o J) + 2*Cfg.σ := by
  have hm : mixed g P F (letter g o) := (by decide : 1<2).trans_eq hc.symm
  have hσ : 0 ≤ Cfg.σ := by decide +kernel
  rw [irregularCharge]
  split
  next h₁ =>
    have he : (kept g P F h T o).card = 2 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp h₁).2
    have hh := sum_le_sum fun _ hj => adjust_scaled R ho hm hj
    rw [sum_const,nsmul_eq_mul,he,Nat.cast_ofNat] at hh
    have hn : 0 ≤ (∑ J ∈ kept g P F h T o, fund a z o J) := sum_nonneg fun _ _ => fund_nn R o _
    linarith only [hh,hn,hσ]
  have hh := sum_le_sum fun _ hj => low_net R ho hc hj
  have hl : ((kept g P F h T o).card:ℚ) ≤ 2 := by
    exact_mod_cast (held_bound (h:=h) (T:=T)).trans_eq hc
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hh
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hl hσ))

theorem contribute (ho : o ∈ book g T) (hc : nc g P F o = 2)
    (hk : a.known (letter g o)) :
    (∑ J ∈ kept g P F h T o, fund a z o J) + (profile g P F h T o).free * Cfg.d ≤ receipts a z o := by
  have hm : mixed g P F (letter g o) := (by decide : 1<2).trans_eq hc.symm
  have hh := sum_le_sum fun _ hj => idle_free R hm hj (hk _ (at_free.mp hj).1)
  rw [sum_const,nsmul_eq_mul] at hh
  rw [(counts_valid a ho hc).2]
  have hd : 0 ≤ ∑ J, deposit a z o J := sum_nonneg fun _ _ => deposit_nn R ho _
  linarith only [hh,hd,reserve_sum R ho]

theorem differential {n : ℕ} (plan : Rails.Schedule a p n) (hp : Rails.Last g P F T p)
    (ho : o ∈ book g T) (hc : nc g P F o = 2) :
    irregularCharge g P F h T z o + speaking g P F h T o + (∑ J ∈ unheld g P F h T o, tax a p o J) ≤
      quoted g P F h T s₀ z o + extra a s₀ plan o := by
  have hh : (profile g P F h T o).irreg (Pricing.priority g P h (letter g o)) (fat g F o) (z (letter g o)).sendB (s₀ (letter g o)) (Pricing.fraction g P h (letter g o)) ≤ quoted g P F h T s₀ z o :=
    (quotes R ho hc default_ok default_ok).2.2.2.2
  let D := irregularCharge g P F h T z o + speaking g P F h T o
  let first := D + (profile g P F h T o).free * Cfg.due - Cfg.b3 * (s₀ (letter g o))
  have he : (if (profile g P F h T o).forced (Pricing.priority g P h (letter g o)) then first else
      max first (D + ((profile g P F h T o).free-1:ℕ)*Cfg.due)) ≤ quoted g P F h T s₀ z o := by
    simp only [Rate.Pair.irreg,beq_iff_eq,profile,first,D,irregularCharge,speaking] at hh ⊢
    exact hh
  by_cases hm : mandatory g P F h T p o
  · rw [extra,ite_eq_left hm]
    have h₁ : first ≤ quoted g P F h T s₀ z o := by
      split at he
      · exact he
      exact (le_max_left ..).trans he
    have h₂ := sum_le_sum (s:=unheld g P F h T o) fun _ hj => free_tax (a:=a) (p:=p) hj
    rw [sum_const,nsmul_eq_mul,← (counts_valid a ho hc).2] at h₂
    exact (add_le_add le_rfl h₂).trans (sub_le_iff_le_add.mp h₁)
  have hf : ¬(profile g P F h T o).forced (Pricing.priority g P h (letter g o)) = true := fun h => hm (forced hc h)
  rw [ite_eq_right hf] at he
  have h₂ := unrequested (a:=a) ho hp hc hm
  rw [← (counts_valid a ho hc).2] at h₂
  rw [extra,ite_eq_right hm,add_zero]
  exact (add_le_add le_rfl h₂).trans ((le_max_right ..).trans he)

theorem irregular_pair {n : ℕ} (plan : Rails.Schedule a p n) (hp : Rails.Last g P F T p)
    (ho : o ∈ book g T) (hc : nc g P F o = 2)
    (hk : a.known (letter g o)) (hn : ¬a.normal o.1 o.2) :
    totalDue a p z o ≤ (output a L s₀ z plan) o := by
  have hq := quote_pay R plan ho hc hk
  rw [ite_eq_right hn,add_zero] at hq
  rw [totalDue,cost,ite_eq_right hn,net_identity ho]
  linarith only [hq,tax_total (a:=a) (p:=p) ho,corrections R ho hc,
    contribute R ho hc hk,differential R plan hp ho hc,buffer_nn a o,(show 0 ≤ Cfg.σ by decide +kernel)]

end
end R65.Stop.Mixed
