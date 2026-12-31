import RP.SF165.Supply.NoAnchor

/-! The two lower bounds at an inaccessible first name. A row may be
present on both sides of an event. Counting every occurrence on the
opposite side up to the last visit suffices, without choosing an order
between simultaneous blocks. -/
namespace R65.Supply.Pins
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Era (word sumOver sums nonnegative_sum frozen residual_price label_bill)
open R67.Net (tag)
open R65.Supply.Transport (Trace Frame)
open scoped Classical
variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    [QCode V] [QCode E] [QCode D]
    {g : Net V E D} {P F A W : Finset E} {H R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {U J : Finset V} {x v z : V} {e : E} {d : D} {r : Era V E}
    {i j : Mask D} {I B S : Finset (Mask D)} {Y₀ : Finset (V × V)}
    {s : Mask D → ℚ} {τ : ℚ} {b : ListOf D} {full : Bool}

open R67.Era (Occ timesOf book at_book mem_times letter weight total owners owner_iff
  tree tree_sub support support_sub profile profile_total classify)
open R67.Era.Season (Scene timely)
variable [q₀ : R67.Era.Season.Precision] {c : Scene g P F h Y T}
    {L : Finset E} {α : Mask D → Bool} {z₀ : Finset V → ℚ} {o : Occ V E}

open R67.Era (count parent_part)
open R67.Era.Season.Scene.Brief (young waiting slack stranded foreign not_late pure_lost)

variable {a : Batch g P F h Y T s b full H}

variable {Z : Finset E}

def pairTime (g : Net V E D) (P F : Finset E) (T : Finset (Era V E))
    (J : Finset V) (R : Finset D) (Z : Finset E) (i : Mask D) (d : D) :=
  if bothFree g P F J R Z d then doubleTime g F T i else 0

namespace Confined
variable {p : a.State} (u : Confined c J R Z a p I)
include u

theorem single_and_double (hi : i ∈ young c J)
    (hq : Pricing.priority g P h i=true) (hn : i ∉ I)
    (hd : i d≠0) (hx : unpegged g P F J R Z d x) :
    g.publicTime P h i + ((span c R i).via+(span c R i).other) ≤
      u.amount i + 2*g.lastVisit P h i := by
  have hu := mem_filter.mp hi
  have he : total (timesOf g T i) (fun o => 1+doubles g F o) ≤
      total (timesOf g T i) (fun o => u.value o+2*away x o) := by
    apply total.le
    intro o ho
    obtain ⟨hb,hl⟩ := mem_times.mp ho
    exact u.off_value hb (hl.symm ▸ hu.2) (hl.symm ▸ hq)
      (hl.symm ▸ hn) (hl.symm ▸ hd) hx
  rw [total.add,total.amount c.clock,one_mul,double_sum c R,total.add,total.scale] at he
  exact he.trans (add_le_add (le_add_of_nonneg_right (u.wages_nn _))
    (mul_le_mul_of_nonneg_left (away_bound c hu.1 hd hx.1) (by norm_num)))

theorem two_free (hi : i ∈ young c J)
    (hq : Pricing.priority g P h i=true) (hn : i ∉ I)
    (hd : i d≠0) (hx : bothFree g P F J R Z d) :
    (span c R i).single + gapA c R i + 2*doubleTime g F T i ≤ u.amount i := by
  have hu := mem_filter.mp hi
  have he : total (timesOf g T i) (fun o => 1+doubles g F o) ≤
      total (timesOf g T i) u.value := by
    apply total.le
    intro o ho
    obtain ⟨hb,hl⟩ := mem_times.mp ho
    exact u.both_value hb (hl.symm ▸ hu.2) (hl.symm ▸ hq) (hl.symm ▸ hn)
      (hl.symm ▸ hd) hx
  rw [total.add,total.amount c.clock,one_mul,←span_time c R i,double_sum c R] at he
  have hb := paired_bound g F T i
  rw [double_sum c R] at hb
  have h₁ := ((span c R i).A_bound (Pricing.exposure_fraction c.history hu.1).1).2
  refine le_trans ?_ (he.trans (le_add_of_nonneg_right (u.wages_nn _)))
  unfold gapA Rate.Span.total
  linarith only [h₁,hb,(span c R i).nonneg.2.2.2]

theorem unreachable (hi : i ∈ young c J)
    (hq : Pricing.priority g P h i=true) (hn : i ∉ I)
    (hd : i d≠0) (hx : ¬availableAt g P F J R Z d) :
    (span c R i).single + gapA c R i + 2*pairTime g P F T J R Z i d ≤ u.amount i := by
  rw [pairTime]
  split
  next he => exact u.two_free hi hq hn hd he
  rw [mul_zero,add_zero]
  obtain ⟨x,hx⟩ := missing_end hx
  have h₀ := u.single_and_double hi hq hn hd hx
  have ha := u.pay_single u.prior (mem_filter.mp hi).2 hn
  rw [gapA,Dues.gainA_eq,span_time c R,Pricing.exposure_time (mem_filter.mp hi).1 hq,
    add_max,add_zero]
  exact max_le ha (by linarith only [h₀])

theorem extra_via (hi : i ∈ young c J)
    (hq : Pricing.priority g P h i=true) (hn : i ∉ I)
    (hd : i d≠0) (hx : ¬availableAt g P F J R Z d)
    (hr : a.realUse p I ⊆ support F c.paths R) :
    (span c R i).single+2*(span c R i).other+gapU c R i ≤ u.amount i := by
  have hv := u.resting u.prior (mem_filter.mp hi).2 hn hr
  obtain ⟨x,hx⟩ := missing_end hx
  have h₀ := u.single_and_double hi hq hn hd hx
  have hm : (span c R i).single+(span c R i).via+(span c R i).other ≤ g.publicTime P h i := by
    rw [←span_time c R,Rate.Span.total]
    exact le_add_of_nonneg_right (span c R i).nonneg.2.2.2
  rw [gapU,Dues.gainU_eq,span_time c R,add_mul,one_mul,
    Pricing.exposure_time (mem_filter.mp hi).1 hq,add_max,add_zero]
  exact max_le hv (by linarith only [h₀,hm])

end Confined
end
end R65.Supply.Pins
