import RP.SF167.Stage
namespace R67.Net
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] (g : Net V E D)
    {F I M R C T : Finset E} {U B A S : Finset V} {x y z' a : V} {e i j : E}
    {p d : V → ℚ} {w : E → ℚ}
variable {P Q H K : Finset E} {h : History E}
variable {Z L K' U' : Finset (TrialID V E)} {i' : TrialID V E}
variable (hr : g.Roster P h S p) {Y : ℚ} {n : ℕ}
variable [Fintype E]
variable {scan : g.Scans hr} (a : g.Stages hr scan)


def stopAt (a : g.Stages hr scan) : Finset E :=
  g.delivery h P (a.readout levels).items

theorem stopAt_total (hh : g.Progress P g.cost h) (a : g.Stages hr scan) :
    g.completes P (g.stopAt hr a) ∧ g.bill (g.stopAt hr a) ≤ 2*g.volume h P := by
  obtain ⟨hs,hb⟩ := g.trial_delivery hh hr (a.readout levels).items
  have hc := (a.readout levels).cap
  rw [g.scaled_score,rateAt_last,div_one,trialFee,← add_assoc] at hc
  exact ⟨hs,hb.trans hc⟩

theorem discounts (n : ℕ) (A : g.Stage hr n) :
    g.realBill P A.items / (2*rateAt n) + g.trialFee h P p A.items ≤ ∑ v, A.rebates v := by
  have hl := A.clear.lower
  rw [g.scaled_bill,g.marked_price hr n A.clear.actual] at hl
  have he : g.realBill P A.items / (2*rateAt n) = g.realBill P A.items / rateAt n /2 := by
    rw [div_div, mul_comm (rateAt n)]
  rw [he,trialFee]
  change g.overlay.rent A.items p + _ ≤ _ at hl
  linarith only [hl]

def actual_path (hh : g.Progress P g.cost h) (a : g.Stages hr scan) :
    PricePath (g.volume h P) (g.bill (g.stopAt hr a)) where
  C n := g.realBill P (a.readout n).items
  V n := g.trialFee h P p (a.readout n).items
  marks n := ∑ v, (a.readout n).rebates v
  start := by
    have he := (a.readout 0).cap
    rw [g.scaled_score,rateAt_start] at he
    have hz : 0 < z := by norm_num [z]
    have hh' := mul_le_mul_of_nonneg_left he hz.le
    rw [mul_add,mul_div_cancel₀ _ hz.ne'] at hh'
    linarith only [hh']
  terminal := by
    have he := (g.trial_delivery hh hr (a.readout levels).items).2
    rw [add_assoc] at he
    exact he
  refund n _ := g.discounts hr n (a.readout n)
  step n _ := g.scaled_return hr _ _ _ (a.next n).1

theorem same_comparison (hh : g.Progress P g.cost h) (a : g.Stages hr scan)
    (hc : g.ready P h p Z) (hb : g.realBill P Z ≤ g.bill F)
    (hv : g.trialFee h P p Z = Y) :
    (g.actual_path hr hh a).admissible (g.bill F) Y := by
  intro n _
  have he := (a.readout n).clear.upper Z (g.ready_iff.mp hc)
  rw [g.scaled_score,hv] at he
  exact he.trans (add_le_add (add_le_add
    (div_le_div_of_nonneg_right hb (rateAt_pos n).le) le_rfl) le_rfl)

theorem general_high (hh : g.Progress P g.cost h) (a : g.Stages hr scan) (hf : g.completes P F) :
    ∃ K Y, g.Groups P h S p (realIds V (P ∪ F)) K Y ∧
    Y ≤ g.volume h P ∧ (g.actual_path hr hh a).admissible (g.bill F) Y ∧
    g.bill (g.stopAt hr a) ≤ 2*u*g.volume h P + haltWeight*g.bill F + k*Y +
      quoteSlack*k*g.volume h P := by
  obtain ⟨K,Y,hG,hZ,hb,hv,hy⟩ := g.comparison_trial hr hf
  have ha := g.same_comparison hr hh a hZ hb hv
  exact ⟨K,Y,hG,hy,ha,(g.actual_path hr hh a).bound ha (g.total_volume hr) hy⟩

end
end R67.Net
