import RP.SF165.Supply.Bridge

/-! All prices at one owner. The unscaled imbalance is computed before
any of the masks is drawn, on the full exposure of each basic row. -/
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


def face (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (i : Mask D) :=
  min (2*nonSingle g F T i - g.publicTime P h i)
      (Pricing.fraction g P h i*g.publicTime P h i)

def unitPay (g : Net V E D) (P F : Finset E) (h : History E) (T : Finset (Era V E))
    (i : Mask D) :=
  (g.publicTime P h i+max 0 (2*nonSingle g F T i-(1+Pricing.fraction g P h i)*
    g.publicTime P h i))/2 - more g F T i

def skew (a : Scene g P F h Y T) (J : Finset V) (i : Mask D) :=
  if i+finalMask g P F T J ∈ otherBasic a J then
    |face g P F h T i-face g P F h T (i+finalMask g P F T J)| else 0

def skewSum (a : Scene g P F h Y T) (J : Finset V) :=
  ∑ i ∈ otherBasic a J,skew a J i

def specials (a : Scene g P F h Y T) (J : Finset V) :=
  total (book g T) fun o => if special a J o then 1 else 0

def benchmark (a : Scene g P F h Y T) (J : Finset V) (s₀ : Mask D → ℚ) :=
  let H := finalMask g P F T J
  s₀ H*g.publicTime P h H + nonSingle g F T H - more g F T H +
    (∑ i ∈ otherBasic a J,unitPay g P F h T i) + specials a J/4

omit [DecidableEq D] in
theorem skew_nonnegative (a : Scene g P F h Y T) (J : Finset V) :
    0 ≤ skewSum a J :=
  sum_nonneg fun i _ => by unfold skew;split <;> first | exact abs_nonneg _ | exact le_rfl

omit [DecidableEq D] in
theorem basic_head (a : Scene g P F h Y T) (hj : Hold g P F h T J) :
    finalMask g P F T J ∈ a.pureWords J :=
  Ledger.basic_last a (Rebate.last a.clock hj)

omit [DecidableEq D] in
theorem other : i ∈ otherBasic a J ↔ i ≠ finalMask g P F T J ∧ i ∈ a.pureWords J :=
  mem_erase

omit [DecidableEq D] in
theorem other_label (hi : i ∈ otherBasic a J) : i ∈ g.labels P h :=
  (mem_filter.mp (other.mp hi).2).1

omit [DecidableEq D] in
theorem basic_label (hi : i ∈ a.pureWords J) : i ∈ g.labels P h :=
  (mem_filter.mp hi).1

end
end R65.Supply.Bias
