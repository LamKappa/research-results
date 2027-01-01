import RP.SF165LP.Inputs
import RP.SF165LP.Layers
import RP.SF165LP.MeanBound

/-! Extract simultaneous refunds and the common charge before passing to a
minimum. Only the final specialization uses the fixed payment certificate. -/
namespace R65.Journal
noncomputable section
open R67 R67.Net Finset
open scoped Classical

theorem nonneg_award (d : Exposure) : 0 ≤ d.award := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := d.nonneg
  unfold Exposure.award Exposure.tracks Cfg.doc Cfg.rate Cfg.due Cfg.a
  positivity

variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
  [DecidableEq V] [DecidableEq E] [DecidableEq D]
  [QCode V] [QCode E] [QCode D] {g : Net V E D} {P F : Finset E}

/-- Both sides apply to the same F and the same allocation of its intervals. -/
theorem joint_terms (cert : App.Funds Rate.p3) (hr : App.Request g P)
    (hf : g.Minimal P F) :
    g.bill (App.halt g P (App.ordinary g P) App.span) ≤ avg g P ∧
    Sale.Local (ledger g P) g P (R67.LP.y g (Orders.order E) P)
      (g.ordinaryY (Orders.order E) P) ∧
    ∃ (w : Mask D → ℚ) (A : ℚ),
      fits g (Orders.order E) P w ∧
      pricesOK g (ledger g) (avg g) (Orders.order E) P (g.bill F) A w ∧
      R67.Pricing.removal g P F w := by
  let _ : Nonempty D := (Public.nonempty hr.2.2).1
  let _ : Nonempty V := (Public.nonempty hr.2.2).2
  let h := App.ordinary g P
  have hh := App.step hr
  obtain ⟨Y,T,K,b,c,u,_⟩ := Public.compare_all hh hr.2.1 hf.serves
  obtain ⟨hc,hz⟩ := mean_bound App.span_ok g P F h hr.2.1 hr.2.2 hh hf Y T K b c u
  obtain ⟨w,hw⟩ := cert g P F h hr.2.1 hr.2.2 hh hf (App.index hr)
    (App.required hr) Y T K b c u
  let d := Public.Meter.read g P F T (Public.lastName g P h) b
  have ha := finishClock (g.total_volume (App.primary hh).roster) hz
  have hm : ledger g P =
      Ledger.issued Rate.p3 g P h (App.required hr) (App.index hr) ∅ := by
    unfold ledger
    rw [dite_eq_left hr]
  refine ⟨hc,?_,w,d.award,hw.bounded,?_,hw.removal⟩
  · rw [hm]
    exact hw.local_ok ∅
  refine ⟨nonneg_award d,ha,?_⟩
  rw [hm]
  exact hw.gain hf ∅


end
end R65.Journal
