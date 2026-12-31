import RP.SF165.Supply.RelayOrder
import RP.SF165.Supply.Inactive

/-! Joint original-material bound for the two physical comparisons
of a single measured owner (C18 relay and dual-time clauses). The first
alternative includes the simultaneous double-appearance bonus. -/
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
    {U J : Finset V} {x z : V} {e : E} {d : D} {r : Era V E}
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

variable {Z : Finset E} {go : Bool} {d₀ : D}

def activeExtra (c : Scene g P F h Y T) (J : Finset V) (R : Finset D) (Z : Finset E)
    (s : Mask D → ℚ) (b : ListOf D) (i : Mask D) :=
  if live g P h s b i then
    if availableAt g P F J R Z (b.packet i center) then G c R s i
    else gapA c R i + 2*pairTime g P F T J R Z i (b.packet i center)
  else 0

def restingExtra (c : Scene g P F h Y T) (J : Finset V) (R : Finset D) (Z : Finset E)
    (s : Mask D → ℚ) (b : ListOf D) (i : Mask D) :=
  if live g P h s b i ∧ ¬availableAt g P F J R Z (b.packet i center) then gapU c R i else 0

def branch (c : Scene g P F h Y T) (J : Finset V) (R : Finset D) (Z : Finset E)
    (s : Mask D → ℚ) (b : ListOf D) (go : Bool) :=
  if go then singlesDue c J R + ∑ i ∈ young c J,activeExtra c J R Z s b i
  else singlesDue c J R + doubleDue c J R + ∑ i ∈ young c J,restingExtra c J R Z s b i

def quota (c : Scene g P F h Y T) (J : Finset V) (R : Finset D) (Z : Finset E)
    (s : Mask D → ℚ) (b : ListOf D) (go : Bool) (i : Mask D) :=
  (span c R i).single + if go then activeExtra c J R Z s b i else
    2*(span c R i).other + restingExtra c J R Z s b i

def Held (g : Net V E D) (Z : Finset E) (T : Finset (Era V E)) (w : Occ V E → ℚ) :=
  ∀ o ∈ book g T,w o ≤ (weight g Z o:ℚ)


omit [QCode V] [QCode E] [QCode D] [DecidableEq D] in
theorem branch_eq (c : Scene g P F h Y T) (J : Finset V) (R : Finset D) (Z : Finset E)
    (s : Mask D → ℚ) (b : ListOf D) (go : Bool) :
    branch c J R Z s b go = slack c J + ∑ i ∈ young c J,quota c J R Z s b go i := by
  cases go <;> simp [branch,quota,singlesDue,doubleDue,sum_add_distrib,add_assoc]

namespace Relay
variable (u : Relay c J s b R B L Z) (v : Seed c J s b R Z H)
include u v

theorem active (p : (u.shipment v true).State)
    (hp : Confined c J R Z (u.shipment v true) p I) (hi : i ∈ young c J) :
    quota c J R Z s b true i ≤ hp.amount i := by
  rw [quota,ite_eq_left rfl,activeExtra]
  by_cases h : live g P h s b i
  · rw [ite_eq_left h]
    split
    next ha =>
      have hc := hp.priority rfl hi True (fun _ => h.2)
        (fun _ hg hr hh =>
          in_cohort.mpr ⟨in_candidate.mpr ⟨⟨hi,h⟩,hg,hr,ha⟩,rfl,hh⟩)
      simpa only [ite_true] using hc
    next ha =>
      have hn : i ∉ I := fun hs => ha
        (in_candidate.mp (in_cohort.mp (hp.sub hs)).1).2.2.2
      rw [←add_assoc]
      exact hp.unreachable hi h.2.1 hn (u.books.law.marks i h.1 center) ha
  rw [ite_eq_right h,add_zero]
  exact hp.pay_single rfl (mem_filter.mp hi).2 fun hs =>
    h (in_candidate.mp (in_cohort.mp (hp.sub hs)).1).1.2

theorem passive (p : (u.shipment v false).State)
    (hp : Confined c J R Z (u.shipment v false) p I) (hi : i ∈ young c J) :
    quota c J R Z s b false i ≤ hp.amount i := by
  have hn : I=∅ := eq_empty_iff_forall_notMem.mpr
    fun _ he => Bool.false_ne_true (in_cohort.mp (hp.sub he)).2.1
  have hi' : i ∉ I := by simp [hn]
  have hr : (u.shipment v false).realUse p I ⊆ support F c.paths R :=
    ((u.supply v false).roots_only c.clock p hn).trans (carried_into.trans u.supported)
  rw [quota,ite_eq_right Bool.false_ne_true,←add_assoc,restingExtra]
  split
  next h =>
    exact hp.extra_via hi h.1.2.1 hi' (u.books.law.marks _ h.1.1 _) h.2 hr
  rw [add_zero]
  exact hp.resting rfl (mem_filter.mp hi).2 hi' hr

theorem revenue (go : Bool) (p : (u.shipment v go).State)
    (hp : Confined c J R Z (u.shipment v go) p I) (w : Occ V E → ℚ)
    (hw : Elsewhere c J w) (hz : Held g Z T w) :
    total (book g T) w+branch c J R Z s b go ≤
      (u.shipment v go).income p I + 300*Era.charge g P F T J (c.cap J) := by
  rw [branch_eq,← add_assoc]
  have hn := hp.ledger w (quota c J R Z s b go) hw
    (fun o ho => (hz o ho).trans (Nat.cast_le.mpr (hp.reserved u.saved o)))
    (by
      intro i hi
      cases go
      · exact u.passive v _ hp hi
      exact u.active v _ hp hi)
  exact hn.trans (add_le_add le_rfl (seed_exception c J R H u.small v.size))

variable [Fintype E] [Nonempty V]

theorem each (go : Bool) (hτ : 0 ≤ τ) (hd : Denied g P h s τ b .relay)
    (w : Occ V E → ℚ) (hw : Elsewhere c J w) (hz : Held g Z T w) :
    gross g P h s B + total (book g T) w + branch c J R Z s b go ≤
      expense c J τ 900 (B.card+(clients c J s b).card) := by
  obtain ⟨p,I,hp,he⟩ := u.transact v go hτ hd
  have hn := u.revenue v go p hp w hw hz
  unfold expense at he ⊢
  linarith only [he,hn]

omit v in
theorem joint (hτ : 0 ≤ τ) (hd : Denied g P h s τ b .relay)
    (w : Occ V E → ℚ) (hw : Elsewhere c J w) (hz : Held g Z T w) :
    gross g P h s B + total (book g T) w +
      max (branch c J R Z s b true) (branch c J R Z s b false) ≤
        expense c J τ 900 (B.card+(clients c J s b).card) := by
  obtain ⟨H,v⟩ := seeds c J s b R Z
  rw [add_max]
  exact max_le (u.each v true hτ hd w hw hz) (u.each v false hτ hd w hw hz)

end Relay
end
end R65.Supply.Pins
