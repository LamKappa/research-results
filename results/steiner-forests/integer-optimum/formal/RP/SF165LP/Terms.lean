import RP.SF165LP.Pooling
import RP.SF165.Core.Decision
/-! The foreknowledge-free interface between the LP and one actual recursive decision. -/
namespace R65.Journal
noncomputable section
open R67 R67.Net Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
  [DecidableEq V] [DecidableEq E] {g : Net V E D} {a : R67.Front E D}
  {av : Finset E → ℚ} {es : List E} {q : Finset E → Offer E Sale.M}
  {P F : Finset E} {x : E → ℚ}

/-- The order book, pre-replay mean and actual solver agree at every prefix.
The whole proof of savings starts with a fixed minimal completion. -/
structure Comparison (g : Net V E D) (a : R67.Front E D) (av : Finset E → ℚ)
    (es : List E) (q : Finset E → Offer E Sale.M) : Prop where
  possible : g.possible
  listed : ∀ e,e ∈ es
  idle : ∀ P, g.serves P → g.bill (q P).stop = 0
  amount : ∀ P, g.free ⊆ P → ¬g.serves P → g.bill (q P).stop ≤ av P
  same : ∀ P, g.free ⊆ P → ¬g.serves P →
    ∀ i, (q P).take i = (invoice g a es P i).buy
  valid : ∀ P, g.free ⊆ P → ¬g.serves P →
    Sale.Local (a P) g P (R67.LP.y g es P) (g.ordinaryY es P)
  common : ∀ P F,g.free ⊆ P → ¬g.serves P → g.Minimal P F →
    ∃ (w : Mask D → ℚ) (A : ℚ),fits g es P w ∧ pricesOK g a av es P (g.bill F) A w ∧
      R67.Pricing.removal g P F w

theorem supported {n : ℕ} (hl : lift g a av es n P x) : g.Supports P x := by
  cases n with
  | zero => exact hl
  | succ _ => exact hl.1

namespace Comparison
variable (c : Comparison g a av es q)
include c

/-- Proposition 3.1, with all child residuals minimal and contained in the
same parent. The witnesses are chosen *after* the common vector. -/
theorem residuals (hp : g.free ⊆ P) (hn : ¬g.serves P) (hf : g.Minimal P F) :
    ∃ (w : Mask D → ℚ) (A : ℚ),fits g es P w ∧ pricesOK g a av es P (g.bill F) A w ∧
      ∀ t, ∃ R ⊆ F, g.Minimal (nextP g a es P t) R ∧
        g.bill R + (∑ i ∈ (invoice g a es P t).claim, w i) ≤ g.bill F := by
  obtain ⟨w,A,hb,hw,hr⟩ := c.common _ _ hp hn hf
  refine ⟨w,A,hb,hw,fun t => ?_⟩
  obtain ⟨H,hH,hs,hpay⟩ := hr _ (Sale.cert (c.valid _ hp hn) t)
  obtain ⟨R,hR,hmin⟩ := g.residual_minimal hs
  exact ⟨R,hR.trans (hH.trans sdiff_subset),hmin,
    (add_le_add_left (g.bill_mono hR) _).trans hpay⟩

theorem integral (n : ℕ) (hp : g.free ⊆ P) (hf : g.Minimal P F) :
    lift g a av es n P (paidBits F) := by
  induction n generalizing P F with
  | zero => exact g.integral_flow hf
  | succ n ih =>
    refine ⟨g.integral_flow hf,fun hn => ?_⟩
    obtain ⟨w,A,hb,ha,hkids⟩ := c.residuals hp hn hf
    rw [g.value_true]
    refine ⟨w,A,hb,ha,fun t => ?_⟩
    obtain ⟨R,hR,hr,hpay⟩ := hkids t
    refine ⟨paidBits R,R67.LP.true_mono hR,?_,ih (hp.trans subset_union_left) hr⟩
    rwa [g.value_true]

theorem all_edges (n : ℕ) (hf : g.serves F) :
    projection g a av es n (paidBits F) := by
  have h0 : g.completes ∅ F := by simpa [Net.completes] using hf
  obtain ⟨X,hX,hx⟩ := g.residual_minimal h0
  have hs : g.serves X := by simpa [Net.completes] using hx.serves
  have hr : g.completes g.free X := g.lift_serves hs subset_union_right
  obtain ⟨R,hR,hr⟩ := g.residual_minimal hr
  refine ⟨?_,paidBits X,R67.LP.true_mono hX,g.integral_flow hx,
    fun _ => ⟨_,R67.LP.true_mono hR,c.integral n (Subset.refl _) hr⟩⟩
  intro i
  unfold paidBits
  split <;> norm_num

/-- Proposition 3.2 at a feasible point. No fractional decomposition. -/
theorem decision {T A : ℚ} {w : Mask D → ℚ}
    (hp : g.free ⊆ P) (hn : ¬g.serves P) (ht : g.ordinaryY es P ≤ T)
    (hw : fits g es P w) (hc : pricesOK g a av es P T A w)
    (t : Sale.Slot → ℚ)
    (hpay : ∀ j, t j + (∑ i ∈ (invoice g a es P j).claim,w i) ≤ T) :
    g.bill (q P).stop + Cfg.weight*drift g (q P) T t ≤ (Cfg.r-Cfg.ν)*T := by
  have h := all_slots (g.ordinary_spec c.possible es c.listed P) (c.valid _ hp hn) hw ht t hpay
  have he : drift g (q P) T t =
      drift g (Sale.combine (a P) g (R67.LP.y g es P)) T t := by
    apply sum_congr rfl
    intro i _
    rw [c.same P hp hn i]
    rfl
  rw [he]
  exact balance ((g.y_nonneg c.possible es c.listed P).trans ht) (c.amount _ hp hn)
    hc.2.1 hc.2.2 h

end Comparison
end
end R65.Journal

