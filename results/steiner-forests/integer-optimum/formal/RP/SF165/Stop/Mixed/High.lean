import RP.SF165.Stop.Mixed.Reserve

/-! A retained owner with more than two seats uses exactly one of
the two sources of savings. The crossed path and the isolated label
are inspected in the actual graph. -/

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


theorem high_share (ho : o ∈ book g T) (hc : nc g P F o = 2)
    (hw : weight g F o = 2) (hk : a.known (letter g o)) (hj : J ∈ seniorAt g P F h T o) :
    (stage a z J).x + min (saved (stage a z J)) ((stage a z J).D/2) ≤
      fund a z o J + Cfg.σ := by
  have hm : mixed g P F (letter g o) := (by decide : 1<2).trans_eq hc.symm
  obtain ⟨hJ,hg⟩ := at_high.mp hj
  have hh := hg.2
  have hu := confirmed R hm hJ (hk _ hJ)
  have h₀ := ticket_nn R o J
  have hσ : 0 ≤ Cfg.σ := by decide +kernel
  by_cases he : g.isolate P F J (letter g o) = finalMask g P F T J
  · by_cases hf : Rebate.Fav g P F h T J
    · have hs := (Brief.separate_at a ho hm).mpr (hc.trans hw.symm)
      have hv := high_paid a hs hw hj hf he
      have ht := tick R hh hv (by norm_num : (0:ℚ) ≤ 1/2) (pair_cut a ho hc hw)
      linarith only [hu,ht,min_le_right (saved (stage a z J)) ((stage a z J).D/2)]
    have hy := (R.ordinary hh (Bool.eq_false_iff.mpr hf)).ordinary.1
    have hb : saved (stage a z J) ≤ 0 := by
      have hc := R.bounds J
      unfold saved
      linarith only [hc.rest_bound,hc.z,hy]
    linarith only [hu,h₀,hσ,
      (min_le_left (saved (stage a z J)) ((stage a z J).D/2)).trans hb]
  have hs : special a J o := ⟨hm,hJ,hk,hg,hw,he⟩
  rw [fund,passive,ite_eq_left (And.intro hm (And.intro hJ (hk _ hJ))),
    specialPay,ite_eq_left hs]
  linarith only [h₀,hσ,min_le_left (saved (stage a z J)) ((stage a z J).D/2)]

theorem high_peak (ho : o ∈ book g T) (hc : nc g P F o = 2)
    (hk : a.known (letter g o)) (hj : J ∈ seniorAt g P F h T o) :
    Rate.spend (adj a z J) + s₀ (letter g o)*activeTime a z J ≤
      Rate.peakS (s₀ (letter g o)) (fat g F o) (stage a z J) + fund a z o J + Cfg.σ := by
  have hm : mixed g P F (letter g o) := (by decide : 1<2).trans_eq hc.symm
  have hb := Rate.spend_mono (R.adjustment J).2.1
  have hm₀ := le_max_right 0 (((s₀ (letter g o))-1)*(stage a z J).x+
    s₀ (letter g o)*(stage a z J).y)
  rw [Rate.peakS,activeTime]
  by_cases hw : weight g F o = 2
  · simp only [fat,hw,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false]
    have hs := high_share R ho hc hw hk hj
    unfold saved at hs
    linarith only [hb,hm₀,hs]
  simp only [fat,decide_eq_true hw,ite_true,sub_zero]
  have hJ := (at_high.mp hj).1
  have h₀ := confirmed R hm hJ (hk _ hJ)
  linarith only [h₀,ticket_nn R o J,hb,hm₀,show 0 ≤ Cfg.σ by decide +kernel]

end
end R65.Stop.Mixed
