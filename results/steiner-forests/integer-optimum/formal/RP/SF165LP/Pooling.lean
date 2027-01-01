import RP.SF165LP.Base

/-!
The payments of Section 6.7 work for *any* child budgets.
Adapted from RP/SF165/Sale/Pool and Fund in the 1.6563 release.
Retain the inequalities for the specified budgets rather than minimizing
over the child completions. No LP point is used to choose the purchases.
-/
namespace R65.Journal
noncomputable section
open R67 R67.Net Finset
open scoped Classical
variable {V E D : Type} [Fintype D] [DecidableEq E] [Fintype V]
  [DecidableEq V] {g : Net V E D} {P : Finset E}
  {w y : Mask D → ℚ} {h : History E} {m : R67.Market E D}
  {T : ℚ}

def drift (g : Net V E D) (q : Offer E Sale.M) (T : ℚ) (u : Sale.Slot → ℚ) :=
  ∑ j : Sale.Slot, unitCost Sale.M *
    (g.bill (q.take j) + Cfg.r*u j - Cfg.r*T)

open Sale in
omit [Fintype V] [DecidableEq V] in
theorem single_slot (hc : Sale.Local m g P y Y) (t : Sale.Slot)
    (hw : ∀ σ,0 ≤ w σ ∧ w σ ≤ Sale.refundCap*y σ)
    {b : ℚ}
    (h₀ : b + (∑ j ∈ (receipt m g y t).claim,w j) ≤ T) :
    g.bill ((combine m g y).take t) + Sale.r*b - Sale.r*T ≤
      Sale.Pack.estimateTerms m.bid (m.prices g) (fun j => Sale.refundCap*y j) w
        (Sale.Pack.chosen (prices m g y) t) := by
  let A := Sale.Pack.chosen (prices m g y) t
  have hv : ∑ i ∈ A, Bid.debitTo m.bid w i ≤
      (∑ j ∈ (receipt m g y t).claim,w j) +
      ∑ i ∈ A,∑ j ∈ A,Bid.collision m.bid (fun j => Sale.refundCap*y j) i j := by
    unfold receipt
    rw [Bid.safe_total _ A (fun i _ => hc.cert i) (fun i _ => hc.names i),← sum_add_distrib]
    exact sum_le_sum fun i _ => Bid.cancellation _ _ hw i
  have hu : g.bill ((combine m g y).take t) ≤ ∑ i ∈ A, m.prices g i := Bid.pool_bound _ A g
  unfold Sale.Pack.estimateTerms
  rw [sum_sub_distrib,← mul_sum]
  unfold A at *
  linarith only [hu,mul_le_mul_of_nonneg_left hv Sale.r_pos.le,
    mul_le_mul_of_nonneg_left h₀ Sale.r_pos.le]

open Sale in
theorem all_slots (hh : g.Progress P g.cost h)
    (hc : Sale.Local m g P (g.publicTime P h) (g.volume h P))
    (hw : ∀ i,0 ≤ w i ∧ w i ≤ Sale.refundCap * g.publicTime P h i)
    (ht : g.volume h P ≤ T) (u : Sale.Slot → ℚ)
    (hr : ∀ i,u i + (∑ j ∈ (receipt m g (g.publicTime P h) i).claim,w j) ≤ T) :
    Cfg.p*drift g (combine m g (g.publicTime P h)) T u ≤
      Cfg.p*m.C g - Sale.J*m.earned w + Cfg.ζ*T := by
  let y := g.publicTime P h
  have he := all_scaled m.bid (g.ledger_funded hh) m.nn hc.total hc.cert
  have ub := Sale.Pack.universal m.bid m.mass (m.prices g) (fun j => Sale.refundCap*y j)
    (fun i => ⟨m.nn i,hc.one i⟩) hc.total
    (fun j => mul_nonneg Sale.ref_pos.le (g.public_nn _ _ j)) he w hw
  have mid := mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (single_slot hc i hw (hr i)) Sale.unit_pos.le)) Cfg.p_pos.le
  have h₁ := mid.trans ub
  have hsum : (∑ σ,Sale.refundCap*y σ) = Sale.refundCap*g.volume h P := by
    rw [← mul_sum, show (∑ σ,y σ) = _ from g.sum_public hh]
  rw [hsum] at h₁
  apply h₁.trans
  rw [add_assoc]
  exact add_le_add le_rfl (Sale.remainder hc.settled ht)

theorem balance {Y Z Zbar A C R D : ℚ}
    (ht : 0 ≤ T) (hz : Z ≤ Zbar)
    (stop : Zbar ≤ 2*Cfg.μ*Cfg.u*Y + (Clock.k'+Clock.err)*T + Cfg.μ*Cfg.p*A)
    (pay : Cfg.p*A + Cfg.p*C - Sale.J*R ≤ 2*Cfg.u*(T-Y)+Cfg.ν*T)
    (purchase : Cfg.p*D ≤ Cfg.p*C - Sale.J*R + Cfg.ζ*T) :
    Z + Cfg.weight*D ≤ (Cfg.r-Cfg.ν)*T := by
  have h : Cfg.p * (A+D) ≤ 2*Cfg.u*(T-Y) + (Cfg.ν+Cfg.ζ)*T := by
    linarith only [pay,purchase]
  have hb := mul_le_mul_of_nonneg_left h Cfg.μ_pos.le
  have he := mul_le_mul_of_nonneg_right Clock.check.total ht
  unfold Cfg.weight
  linarith only [hz,hb,stop,he]

end
end R65.Journal

