import RP.SF165.Supply.Integrated
import RP.SF165.Supply.Idle

/-! End of the physical procurement argument. A unit upper price
is available simultaneously for each protected readout. The idle
weight and all per-owner time coefficients are the actual common ones. -/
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
    {Q : Partition V}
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

open Ledger (Round Registers stage activeTime passive specialPay)
variable (u : Round c Z B₀ key b s τ z) (N : Registers c)

omit [QCode V] [QCode E] [QCode D] [DecidableEq D] [Fintype E] [Nonempty V] [Nonempty D] in
theorem wait_total (c : Scene g P F h Y T) (z : Mask D → Rate.Action) (J : Finset V) :
    (∑ i ∈ g.labels P h,Ledger.support c z J i) =
      (∑ i ∈ g.labels P h,noTime c J z i) +
      (∑ i ∈ g.labels P h,passive c z J i*g.publicTime P h i) +
      total (book g T) (specialPay c z J) := by
  simp only [Ledger.support,noTime,sum_add_distrib,total.split c.clock (specialPay c z J)]

include u N
omit [Nonempty D] in
theorem owner (J : Finset V) {v : ℚ}
    (hy : total (book g T) (specialPay c z J)+v ≤
      (stage c z J).y*limitPrice c J (N.names J) s b τ z) :
    (∑ i ∈ young c J,earlyCash c (N.names J) s b z i) +
      (∑ i ∈ g.labels P h,Ledger.support c z J i) + v ≤
        first c J (N.names J) s z + wallet c J (N.names J) s b τ (activeTime c z J) := by
  have h₁ := holder u N J hy
  have h₂ := exact_bill c J (N.names J) s b z
  rw [wait_total]
  linarith only [h₁,h₂]

omit [Nonempty D] in
theorem account (q : Ledger.Rails.Schedule c r Grades.seats) (extra : Finset V → ℚ)
    (hy : ∀ J,total (book g T) (specialPay c z J)+extra J ≤
      (stage c z J).y*limitPrice c J (N.names J) s b τ z) :
    (∑ i ∈ g.labels P h,Ledger.anchor c q.other s (activeTime c z) i*g.publicTime P h i) +
      (∑ J,((∑ i ∈ young c J,earlyCash c (N.names J) s b z i) +
        (∑ i ∈ g.labels P h,Ledger.support c z J i)+extra J)) ≤
          (1+910*Cfg.ε)*g.bill F :=
  (add_le_add le_rfl (sum_le_sum fun J _ => owner u N J (hy J))).trans
    (combined u N q _ (fun J => (u.bounds J).active_min) (fun J => (u.bounds J).total))

omit [Nonempty D] in
theorem all_rows (q : Ledger.Rails.Schedule c r Grades.seats) (extra : Finset V → ℚ)
    (hy : ∀ J,total (book g T) (specialPay c z J)+extra J ≤
      (stage c z J).y*limitPrice c J (N.names J) s b τ z) :
    (∑ i ∈ g.labels P h,(Ledger.anchor c q.other s (activeTime c z) i*g.publicTime P h i +
       ∑ J,Ledger.support c z J i)) +
      (∑ J,((∑ i ∈ young c J,earlyCash c (N.names J) s b z i)+extra J)) ≤
          (1+910*Cfg.ε)*g.bill F := by
  have he := account u N q extra hy
  rw [sum_add_distrib,sum_comm (s:=g.labels P h),sum_add_distrib (s:=univ)]
  rw [sum_add_distrib,sum_add_distrib] at he
  linarith only [he]

end
end R65.Supply.Period
