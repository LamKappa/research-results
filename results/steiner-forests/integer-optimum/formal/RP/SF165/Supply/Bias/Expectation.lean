import RP.SF165.Supply.Bias.Earned
import RP.SF165.Supply.Bias.Law

/-! The correction price is exactly the slope truncation in the
expected cash. Each complete pair contributes twice to the displayed
sum, so the final multiplier on that sum is one eighth. -/
namespace R65.Supply.Bias
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open scoped Classical

open R67.Era (word Occ timesOf book at_book mem_times letter weight total owners owner_iff
  tree tree_sub support support_sub finalMask)
open R67.Era.Season (Scene timely)
open R67.Era.Season.Scene.Brief (otherBasic nonSingle singleTime more two_parts mixed)
open R67.Guard (clip clip_eq)
open Ledger (Round Registers stage special)
open Rebate (Hold Fav)

variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    {g : Net V E D} {P F : Finset E} {R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {J K : Finset V} {o : Occ V E} {d : D}
    {i j H : Mask D} {I B S : Finset (Mask D)}
    {s₀ : Mask D → ℚ} {τ : ℚ} {L : ListOf D}
    [prec₀ : R67.Era.Season.Precision] {a : Scene g P F h Y T}
    {z : Mask D → Rate.Action} {Z : Finset (TrialID V E)}
    {b : Finset V → Stop.Crown V} {key : Mask D → D}


open Pins.Measurement (core uses)
open Rate.Graph (oneBit_bounds)
variable {f : Read D} {d₀ : D}

open R67.Era.Season.Scene.Brief (difference)
variable {N : Registers a} {p : Rate.Graph.Law (Read D)}

omit [DecidableEq D] in
theorem affine (hi : i ∈ otherBasic a J) (f : Read D) :
    earned a J f i=unitPay g P F h T i+face g P F h T i*(oneBit (f i)-1/2) := by
  have h₁ := two_parts a i
  have h₂ : difference g P F h T i =
      2*nonSingle g F T i - (1+Pricing.fraction g P h i)*g.publicTime P h i := by
    unfold difference
    linarith only [h₁]
  have h₃ : (2*nonSingle g F T i - g.publicTime P h i) -
      Pricing.fraction g P h i*g.publicTime P h i = difference g P F h T i := by rw [h₂];ring
  by_cases hx : 0 < difference g P F h T i
  · have hr : i ∈ repairs a J := mem_filter.mpr ⟨hi,hx⟩
    rw [earned,expense,wanted,ite_eq_left hr,ite_eq_left hr,payoff,unitPay,face,
      min_eq_right (sub_pos.mp (h₃.trans_gt hx)).le,
      max_eq_right (hx.trans_eq h₂).le,show oneBit 1=1 from by simp [oneBit]]
    ring
  have hn : i ∉ repairs a J := fun h => hx (mem_filter.mp h).2
  rw [earned,expense,wanted,ite_eq_right hn,ite_eq_right hn,payoff,unitPay,face,
    min_eq_left (sub_nonpos.mp (h₃.trans_le (le_of_not_gt hx))),
    max_eq_left (h₂.symm.trans_le (le_of_not_gt hx))]
  rw [←h₁]
  ring

namespace Distribution
variable (q : Distribution N J p)
include q
omit [DecidableEq D]

theorem mean_row (hi : i ∈ otherBasic a J) :
    p.avg (fun f => earned a J f i) =
      unitPay g P F h T i + tilt a J i*face g P F h T i := by
  simp only [affine hi]
  rw [Rate.Graph.Law.add,Rate.Graph.Law.const,Rate.Graph.Law.scale,
    Rate.Graph.Law.sub,q.basic i hi,Rate.Graph.Law.const]
  ring

theorem mean_pay :
    p.avg (fun f => ∑ i ∈ otherBasic a J,earned a J f i) =
      (∑ i ∈ otherBasic a J,unitPay g P F h T i)+skewSum a J/8 := by
  rw [Rate.Graph.Law.sums,←sum_tilt,←sum_add_distrib]
  exact sum_congr rfl fun _ hi => q.mean_row hi

theorem mean_shared (ho : o ∈ book g T) :
    (if special a J o then (1:ℚ) else 0)/4 ≤
      p.avg (fun f => shared a J o (f (letter g o))) := by
  by_cases hs : special a J o
  · simp only [shared,ite_eq_left hs,Rate.Graph.Law.sub,Rate.Graph.Law.const]
    linarith only [q.secondary o ho hs]
  simp only [shared,ite_eq_right hs,zero_div,Rate.Graph.Law.const,le_refl]

theorem mean_extra : specials a J/4 ≤ p.avg (extra a J) := by
  have he : p.avg (extra a J) =
      total (book g T) (fun o => p.avg (fun f => shared a J o (f (letter g o)))) := by
    unfold extra total
    rw [Rate.Graph.Law.sums]
    apply sum_congr rfl
    intro o _
    rw [mul_comm _ o.1.len,←Rate.Graph.Law.scale]
    exact p.congr fun _ _ => mul_comm .. 
  rw [he,specials,div_eq_inv_mul,←total.scale]
  exact total.le fun o ho => by rw [←div_eq_inv_mul];exact q.mean_shared ho

end Distribution

variable [Fintype E] [Nonempty V] [QCode V] [QCode E] [QCode D]
theorem earned_all (M : Round a Z b key L s₀ τ z) (N : Registers a)
    (hj : Hold g P F h T J) (hp : Fav g P F h T J) :
    benchmark a J s₀+skewSum a J/8 ≤ Period.limitPrice a J (N.names J) s₀ L τ z := by
  let H := finalMask g P F T J
  let r := s₀ H*g.publicTime P h H+nonSingle g F T H-more g F T H
  obtain ⟨p,q⟩ := distribution N hj
  have hc := p.mono
    (f:=fun f => r+(∑ i ∈ otherBasic a J,earned a J f i)+extra a J f)
    (g:=fun _ => Period.limitPrice a J (N.names J) s₀ L τ z)
    (fun i hi => cleared M N hj hp (q.supported i hi).1 (q.supported i hi).2)
  rw [Rate.Graph.Law.add,Rate.Graph.Law.add,Rate.Graph.Law.const,q.mean_pay,
    Rate.Graph.Law.const] at hc
  change r+(∑ i ∈ otherBasic a J,unitPay g P F h T i)+specials a J/4+skewSum a J/8 ≤ _
  linarith only [hc,q.mean_extra]

end
end R65.Supply.Bias
