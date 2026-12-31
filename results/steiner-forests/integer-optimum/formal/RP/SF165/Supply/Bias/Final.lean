import RP.SF165.Supply.Bias.Expectation

/-! Public XOR revenue for the entire unupgraded measurement time.
No term here charges any of the U, ell or z alternative trials. -/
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


variable [Fintype E] [Nonempty V] [QCode V] [QCode E] [QCode D]

theorem collect (M : Round a Z b key L s₀ τ z) (N : Registers a)
    (hJ : Hold g P F h T J) (hFav : Fav g P F h T J) :
    (stage a z J).rest*benchmark a J s₀ + (stage a z J).lam/2*skewSum a J ≤
      (stage a z J).rest*Period.limitPrice a J (N.names J) s₀ L τ z := by
  have h₀ := M.bounds J
  have ht : 0 ≤ (stage a z J).rest := (mul_nonneg (by norm_num : (0:ℚ)≤4) h₀.lam).trans h₀.four
  have h₁ := mul_le_mul_of_nonneg_left (earned_all M N hJ hFav) ht
  have h₂ := mul_le_mul_of_nonneg_right h₀.four (skew_nonnegative a J)
  linarith only [h₁,h₂]

end
end R65.Supply.Bias
