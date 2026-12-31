import RP.SF165.Supply.Mixture

/-! Group comparison on exactly the public round and schedules
used by settlement. Its explicit allowance includes the two clocks
that turn positive charged awards back into gross amounts. -/
namespace R65.Supply.Period
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Era (word Occ timesOf book at_book mem_times letter weight total owners owner_iff
  tree tree_sub support support_sub)
open R67.Era.Season (Scene timely)
open R67.Era.Season.Scene (Partition together)
open R67.Era.Season.Scene.Brief (young waiting slack stranded foreign not_late pure_lost)
open R65.Supply.Pins (Ordinary Credit Denied span fullDues capital purse gross)
open scoped Classical

variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    [QCode V] [QCode E] [QCode D]
    {g : Net V E D} {P F : Finset E} {H R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {J K : Finset V} {o : Occ V E} {d : D}
    {i j : Mask D} {I B S : Finset (Mask D)}
    {s : Mask D → ℚ} {τ v : ℚ} {b : ListOf D}
    [prec₀ : R67.Era.Season.Precision] {c : Scene g P F h Y T}
    {N : Finset V → Finset D} {Q : Partition V}
    {z : Mask D → Rate.Action} {O : Finset (Finset V)}

open R67.Era.Season.Scene.Brief (withinOwners switchable add_private incomeKnown)
open R67.Era.Season.Scene (bi_cost)
open R67.Era.Docket (Grouped)
variable {X : Finset (Finset V)} {b₀ : Mask D → ℚ} {W κ : Finset V → ℚ}

open Pins (firstDue singlesDue raised doubleDue later wallet gainBoth)
variable [Fintype E] [Nonempty V] [Nonempty D]
    {Z : Finset (TrialID V E)} {r : Finset V → D}
    {B₀ : Finset V → Stop.Crown V} {key : Mask D → D}
    {e : Finset V → ℚ}

section
omit [Nonempty V] [Nonempty D]

theorem fees (B : Ledger.Sheet c b s τ) : fee g P h τ ≤ 2*Cfg.ε*g.bill F := by
  rw [fee,B.total]
  have h₀ := (g.vol_cover c.history g.nn (g.covers_true c.minimal.serves)).trans_eq
    (g.value_true F)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ Cfg.ε_pos.le)
    phys_pos.le).trans_eq (by unfold Cfg.phys;ring)

theorem authorized (B : Ledger.Sheet c b s τ) :
    (∑ J,purse c J τ)+2*fee g P h τ ≤ (1+910*Cfg.ε)*g.bill F := by
  have hq := Pins.purse_bound c B.fee
  have he := fees B
  have ht := mul_le_mul_of_nonneg_right (Ledger.grade_sub B.grade) (g.bill_nn F)
  unfold fee Cfg.phys at *
  linarith only [ht,hq,he]

end

omit [Nonempty D] in
theorem combined (u : Ledger.Round c Z B₀ key b s τ z) (N : Ledger.Registers c)
    (q : Ledger.Rails.Schedule c r Grades.seats) (e : Finset V → ℚ)
    (_hlo : ∀ J,Cfg.active ≤ e J) (hhi : ∀ J,e J ≤ Cfg.o) :
    (∑ i ∈ g.labels P h,Ledger.anchor c q.other s e i*g.publicTime P h i) +
      (∑ J,(first c J (N.names J) s z + wallet c J (N.names J) s b τ (e J))) ≤
      (1+910*Cfg.ε)*g.bill F :=
  (same_periods (Ledger.registered u.book N) N.sub u.terms u.book.fee u.book.material
    q.base q.pair hhi).trans (authorized u.book)

section
omit [QCode V] [QCode E] [QCode D] [DecidableEq D] [Fintype E] [Nonempty V] [Nonempty D]

def earlyCash (c : Scene g P F h Y T) (R : Finset D)
    (s : Mask D → ℚ) (b : ListOf D) (z : Mask D → Rate.Action) (i : Mask D) :=
  (z i).allow*fullDues c R s i + (1-(z i).hazard)*(span c R i).single +
  2*(Cfg.o-Cfg.t)*(span c R i).other +
    if Pins.live g P h s b i then
      (span c R i).dualTime (s i) (Pricing.fraction g P h i) else 0

def noTime (c : Scene g P F h Y T) (J : Finset V) (z : Mask D → Rate.Action) (i : Mask D) :=
  (1-(z i).hazard)*total (timesOf g T i) (waiting c J)

theorem paid_waits (c : Scene g P F h Y T) (J : Finset V) (z : Mask D → Rate.Action) :
    (∑ i ∈ g.labels P h,noTime c J z i) =
      (∑ i ∈ g.labels P h, firstWait c J z i) + (1-Cfg.Q)*Scene.Brief.slack c J := by
  rw [Scene.Brief.slack,total.split c.clock,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold noTime firstWait
  ring

theorem exact_bill (c : Scene g P F h Y T) (J : Finset V) (R : Finset D)
    (s : Mask D → ℚ) (b : ListOf D) (z : Mask D → Rate.Action) :
    first c J R s z + later c J R s b =
      (∑ i ∈ young c J,earlyCash c R s b z i) + ∑ i ∈ g.labels P h,noTime c J z i := by
  have he (i) : earlyCash c R s b z i=firstEarly c R s z i+(1-Cfg.Q)*(span c R i).single+
      (Cfg.o-Cfg.t)*(2*(span c R i).other) +
      (if Pins.live g P h s b i then (span c R i).dualTime (s i) (Pricing.fraction g P h i) else 0) := by
    unfold earlyCash firstEarly
    ring
  rw [paid_waits]
  simp only [first,later,singlesDue,doubleDue,gainBoth,he,sum_add_distrib,←mul_sum]
  ring

end

end
end R65.Supply.Period
