import RP.SF165.Stop.Mixed.Raw

/-! Width-three and larger price tests are evaluated on the same
virtual response as on the rest of the sheet. -/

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


theorem three_quote (ho : o ∈ book g T) (hc : nc g P F o = 3)
    (hw : weight g F o = 3) :
    (z (letter g o)).K + Rate.extraCost (s₀ (letter g o)) ≤ base g P F h s₀ z (letter g o) o + Cfg.σ ∧
    (z (letter g o)).N + Cfg.doc ≤ base g P F h s₀ z (letter g o) o + 1 - Cfg.Q + Cfg.σ := by
  have hi : letter g o ∈ g.labels P h := listed a.clock ho
  have ha := R.terms.money _ hi
  obtain ⟨h₁,h₂⟩ := ha.triple
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₁
  have hk : 0 ≤ Cfg.K := by decide +kernel
  have hh := hk.trans (le_max_left Cfg.K (2*Cfg.K/3+Rate.bonusMax-Rate.bonusFloor))
  rw [many_base hc.ge,hc,hw,ite_eq_left rfl,Nat.cast_ofNat]
  unfold Rate.extraCost
  constructor
  · rw [add_max]
    exact max_le (by linarith only [h₃,hk]) (by linarith only [h₄,hh])
  linarith only [h₂,hk]

theorem many_quote (ho : o ∈ book g T) (hc : 3 ≤ nc g P F o)
    (hw : 4 ≤ weight g F o) :
    (z (letter g o)).K + (nc g P F o:ℚ)*Cfg.K + Rate.extraCost (s₀ (letter g o)) ≤
      base g P F h s₀ z (letter g o) o + Cfg.σ ∧
    (z (letter g o)).N + ((nc g P F o:ℚ)-1)*Cfg.K + Cfg.doc ≤
      base g P F h s₀ z (letter g o) o + Cfg.σ := by
  have hi : letter g o ∈ g.labels P h := listed a.clock ho
  have ha := R.terms.money _ hi
  have hcap := Brief.size_of_owners a ho
  have hv := div_nonneg (mul_nonneg Cfg.r_pos.le (v_nn R hi)) (by norm_num : (0:ℚ) ≤ 3)
  rw [many_base hc]
  rcases hw.eq_or_lt with he|he
  · rw [←he,Nat.cast_ofNat]
    have hh := ha.wide_four (nc g P F o) (hcap.trans_eq he.symm)
    unfold Rate.WideDue at hh
    simp only [decide_eq_true_eq] at hh
    refine ⟨hh.1,hh.2.trans ?_⟩
    split <;> linarith only [hv]
  have hh := ha.wide_all _ _ he hcap
  simp only [Rate.WideDue,Bool.false_eq_true,ite_false,add_zero] at hh
  refine ⟨hh.1.trans ?_,hh.2.trans ?_⟩ <;> split <;> linarith only [hv]

end
end R65.Stop.Mixed
