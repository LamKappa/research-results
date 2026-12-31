import RP.SF165.Sale.Pool
import RP.SF165.Core.Drift

namespace R65.Sale
noncomputable section
open R67 Finset
open scoped Classical
variable {V E D : Type} [Fintype D] [DecidableEq E] [Fintype E] [Fintype V]
  [DecidableEq V] {g : Net V E D} {P F : Finset E}
  {w : Mask D → ℚ} {h : History E} {m : R67.Market E D}
  {Y T C : ℚ} {x : Exposure}

/-- Overlap and packing errors both use only one real upper bound. -/
theorem remainder (hc : C ≤ quoteCap*massCap*Y) (ht : Y ≤ T) :
    J/B₀*(refundCap*massCap*C) + J*eta*(1+massCap)/2*(refundCap*Y) ≤ Cfg.ζ*T := by
  have hh : J/B₀*(refundCap*massCap*C) ≤
      J/B₀*(refundCap*massCap*(quoteCap*massCap*Y)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc
      (mul_nonneg ref_pos.le cap_pos.le)) (div_nonneg J_pos.le B_pos.le)
  apply (add_le_add hh le_rfl).trans
  have hz : 0 ≤ Cfg.ζ := by
    unfold Cfg.ζ
    exact div_nonneg (mul_nonneg (mul_nonneg p_pos.le r_pos.le)
      (by norm_num [Cfg.vmax,Cfg.R])) (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left ht hz)
  apply le_of_eq
  rw [eta,B_eq,J_eq]
  unfold Cfg.ζ
  have hr := ref_pos
  change Cfg.p*Cfg.r/(10^8*refundCap)*(refundCap*Cfg.vmax*(Cfg.R*Cfg.vmax*Y)) +
    Cfg.p*Cfg.r*(1/(10^8*refundCap))*(1+Cfg.vmax)/2*(refundCap*Y) = _
  field_simp

theorem pooled (hh : g.Progress P g.cost h) (hf : g.Minimal P F)
    (hc : Local m g P (g.publicTime P h) (g.volume h P))
    (hw : ∀ i,0 ≤ w i ∧ w i ≤ refundCap * g.publicTime P h i)
    (hr : Pricing.removal g P F w) :
    p*((combine m g (g.publicTime P h)).inc g P (g.bill F)) ≤
      p*m.C g - J*m.earned w + Cfg.ζ*g.bill F := by
  let y := g.publicTime P h
  have he := all_scaled m.bid (g.ledger_funded hh) m.nn hc.total hc.cert
  have ub := Pack.universal m.bid m.mass (m.prices g) (fun j => refundCap*y j)
    (fun i => ⟨m.nn i,hc.one i⟩) hc.total
    (fun j => mul_nonneg ref_pos.le (g.public_nn _ _ j)) he w hw
  have mid := mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (point hc i hw hr) unit_pos.le)) p_pos.le
  have h₁ := mid.trans ub
  have hsum : (∑ σ,refundCap*y σ) = refundCap*g.volume h P := by
    rw [← mul_sum, show (∑ σ,y σ) = _ from g.sum_public hh]
  rw [hsum] at h₁
  have ht := (g.vol_cover hh g.nn (g.covers_true hf.serves)).trans_eq (g.value_true _)
  apply h₁.trans
  rw [add_assoc]
  exact add_le_add le_rfl (remainder hc.settled ht)

theorem funded (hh : g.Progress P g.cost h) (hf : g.Minimal P F)
    (hc : Local m g P (g.publicTime P h) (g.volume h P))
    (hw : ∀ i,0 ≤ w i ∧ w i ≤ refundCap * g.publicTime P h i)
    (hr : Pricing.removal g P F w)
    (hb : p*x.award + p*m.C g - J*m.earned w ≤
      2*Cfg.u*(g.bill F - g.volume h P) + Cfg.ν*g.bill F) :
    Procurement (g.volume h P) (g.bill F)
      ((combine m g (g.publicTime P h)).inc g P (g.bill F)) x := by
  have hp := pooled hh hf hc hw hr
  unfold Procurement
  change p*(x.award + _) ≤ _
  linarith only [hp,hb]

end
end R65.Sale
