import RP.SF165.Stop.Family

/-! The step bound is conditional on the whole actual previous state.
The survival factor applies only to the part of a previous discount
that is still valid. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    [QCode V] {p q : V → ℚ} {x y : V}

namespace Domain
variable {d : Domain V E D} {s : State V E} {t : ℕ}
    {L : List (Contract V E)} {w : Contract V E}

variable [QCode E] {k : ℕ} {c : ℚ}
open R65.Stop.Units

omit [QCode E] in
theorem offer_weight (hd : d.Ok) (hs : d.Sound s) (t : ℕ) :
    mass d.p (d.shop t s).keys ≤ mass d.p d.points :=
  sum_le_sum_of_subset_of_nonneg (hd.shop_ok hs t).o (fun _ _ _ => hd.nn _)

theorem expense (hd : d.Ok) (hs : d.Sound s) (hk : Band.Enough Band.shifts k)
    (hc : d.affordable s t c) :
    measure.eval (fun j => total ((d.shop t s).ask d.net) (d.sales k t s j)) ≤
      Cfg.h*(d.high s+c) + 10*Cfg.h^2*mass d.p d.points :=
  (Shop.legal (hd.shop_ok hs t) hk hc).batch_bill
    (Shop.affords.nn hc (hd.shop_ok hs t)) (offer_weight hd hs t)

theorem behind (hd : d.Ok) (hs : d.Sound s) (hk : Band.Enough Band.shifts k) (t : ℕ) :
    measure.eval (fun j => d.residual s t (d.sales k t s j)) =
      (1-scale (t+1))*((1-Cfg.h)*d.high s) + scale (t+1)*((1-Cfg.h)*d.low s) := by
  unfold residual
  rw [Mean.add,Mean.mul,Mean.mul,old_balance hd hs hk,old_balance hd hs hk]
  rfl

theorem step (hd : d.Ok) (hs : d.Sound s) (hk : Band.Enough Band.shifts k)
    (ht : t < Cfg.N) (hc : d.affordable s t c) :
    measure.eval (fun j => d.book (t+1) (d.next k t s j)) ≤
      d.book t s + Cfg.h*c + 10*Cfg.h^2*mass d.p d.points := by
  have hh (j) := transition hd hs (accepted hd hs hk t j)
  refine le_trans (measure.mono hh) ?_
  rw [Mean.add,Mean.add,Mean.const,behind hd hs hk]
  refine le_trans (add_le_add le_rfl (expense hd hs hk hc)) ?_
  rw [book,scale_step ht]
  exact le_of_eq (by ring)

abbrev Trial (d : Domain V E D) := {s // d.Sound s}

def origin (hd : d.Ok) : d.Trial := ⟨d.start,begin_ok hd⟩

def flow (hd : d.Ok) (hk : Band.Enough Band.shifts k) : Flow V d.Trial where
  fresh s := d.fresh s.val
  step t s := measure.bind fun j => Mean.point
    ⟨d.next k t s.val j, next_ok hd s.property hk t j⟩
  one t s x := unhit hd s.property hk t x
  two t s x y := joint hd s.property hk t x y

def balance (d : Domain V E D) (n : ℕ) (r : d.Trial) := d.book n r.val

end Domain

end
end R65.Stop
