import RP.SF165.Stop.Mixed.Billing
import RP.SF165.Ledger.Phase

/-! Allocate the real crossing receipt to its own ultimate owner.
Different retained owners have different final labels. The other
two support terms are accounted for separately from stranded cash. -/

namespace R65.Stop.Mixed
noncomputable section
open Finset R67 R67.Era R67.Era.Season R67.Era.Season.Scene R65.Ledger
open R67.Era.Season.Scene.Brief (mixed nc splitPart doublePart withinOwners waiting
  stranded realUse θ switchable)
open scoped Classical

variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {s : E → Mask D}
    {Y : ℚ} {T : Finset (Era V E)} {r q : Era V E} {o : Occ V E}
    {U W J K C : Finset V} {i j : Mask D} {d : D} {e : E}
    [tune : Season.Precision] {a : Season.Scene g P F h Y T}
    {L : Supply.ListOf D} {s₀ : Mask D → ℚ} {τ : ℚ}
    {p : Finset V → D} {b : Finset V → Crown V}
    {key : Mask D → D} {Z : Finset (TrialID V E)} {z : Mask D → Rate.Action}
    {Q : Partition V}

def voucher (a : Season.Scene g P F h Y T) (z : Mask D → Rate.Action) (o : Occ V E)
    (i : Mask D) : ℚ :=
  if i ∈ Rebate.pool g P F h T a.paths o then
    Cfg.r*(z i).v*Rebate.cut g P F h T a.paths o else 0

def ticket (a : Season.Scene g P F h Y T) (z : Mask D → Rate.Action)
    (o : Occ V E) (J : Finset V) :=
  if Rebate.Hold g P F h T J then voucher a z o (finalMask g P F T J) else 0

def fund (a : Season.Scene g P F h Y T) (z : Mask D → Rate.Action)
    (o : Occ V E) (J : Finset V) :=
  passive a z J (letter g o) + ticket a z o J + specialPay a z J o

variable [DecidableEq D] [Fintype E] [QCode V] [QCode E] [QCode D]
variable (R : Round a Z b key L s₀ τ z)
include R


theorem voucher_nn (o : Occ V E) (hi : i ∈ g.labels P h) : 0 ≤ voucher a z o i := by
  unfold voucher
  split
  · exact mul_nonneg (mul_nonneg Cfg.r_pos.le (v_nn R hi)) (Rebate.at_tilt ..).1.le
  exact le_rfl

theorem ticket_nn (o : Occ V E) (J : Finset V) : 0 ≤ ticket a z o J := by
  unfold ticket
  split
  next hh => exact voucher_nn R o (last_posted a.clock (Rebate.last a.clock hh))
  exact le_rfl

theorem ticket_total (o : Occ V E) :
    (∑ J ∈ owners g P F (letter g o), ticket a z o J) ≤ Ledger.credit a z o := by
  let X := (owners g P F (letter g o)).filter (Rebate.Hold g P F h T)
  have hj : Set.InjOn (finalMask g P F T) X := by
    intro J hJ K hK he
    have h₁ := last_private (Rebate.last a.clock (mem_filter.mp hJ).2)
    have h₂ := last_private (Rebate.last a.clock (mem_filter.mp hK).2)
    rw [he,h₂] at h₁
    exact (singleton_inj.mp h₁).symm
  have hs : X.image (finalMask g P F T) ⊆ g.labels P h := by
    intro i hi
    obtain ⟨J,hJ,rfl⟩ := mem_image.mp hi
    exact last_posted a.clock (Rebate.last a.clock (mem_filter.mp hJ).2)
  have hh := sum_le_sum_of_subset_of_nonneg (f:=voucher a z o) hs
    (fun _ hi _ => voucher_nn R o hi)
  rw [sum_image hj] at hh
  unfold ticket
  rw [←sum_filter]
  exact hh

theorem idle_nn (J : Finset V) (i : Mask D) : 0 ≤ passive a z J i := by
  unfold passive
  split
  · exact (R.bounds J).x
  exact le_rfl

theorem saved_nn (J : Finset V) : 0 ≤ saved (stage a z J) := by
  have hh := R.bounds J
  unfold saved
  linarith only [hh.z_sub,hh.U,hh.ell]

theorem special_nn (o : Occ V E) (J : Finset V) : 0 ≤ specialPay a z J o := by
  unfold specialPay
  split
  · exact saved_nn R J
  exact le_rfl

theorem fund_nn (o : Occ V E) (J : Finset V) : 0 ≤ fund a z o J :=
  add_nonneg (add_nonneg (idle_nn R J _) (ticket_nn R o J)) (special_nn R o J)

theorem deposit_nn (ho : o ∈ book g T) (J : Finset V) : 0 ≤ deposit a z o J := by
  have hy := (R.terms.money _ (listed a.clock ho)).authorize.2.2.1
  exact mul_nonneg (sub_nonneg.mpr (hy.trans (by decide +kernel)))
    (by unfold waiting;split <;> norm_num)

theorem collect (o : Occ V E) :
    (∑ J ∈ owners g P F (letter g o), fund a z o J) + (∑ J, deposit a z o J) ≤ receipts a z o := by
  have ha := sum_le_sum_of_subset_of_nonneg (f:=fun J => passive a z J (letter g o))
    (subset_univ (owners g P F (letter g o))) (fun _ _ _ => idle_nn R _ _)
  have hb := sum_le_sum_of_subset_of_nonneg (f:=fun J => specialPay a z J o)
    (subset_univ (owners g P F (letter g o))) (fun _ _ _ => special_nn R _ _)
  simp only [receipts,fund,sum_add_distrib]
  linarith only [ha,hb,ticket_total R o]

theorem funds (ho : o ∈ book g T) :
    (∑ J ∈ owners g P F (letter g o), fund a z o J) ≤ receipts a z o :=
  le_trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => deposit_nn R ho _)) (collect R o)

theorem single_fund (ho : o ∈ book g T) (hj : J ∈ owners g P F (letter g o)) :
    fund a z o J ≤ receipts a z o :=
  (single_le_sum (f:=fund a z o) (fun _ _ => fund_nn R o _) hj).trans (funds R ho)

theorem confirmed (hm : mixed g P F (letter g o)) (hj : J ∈ owners g P F (letter g o))
    (ht : timely g P F T a.cap J (letter g o)) :
    (stage a z J).x + ticket a z o J ≤ fund a z o J := by
  rw [fund,passive,ite_eq_left (And.intro hm (And.intro hj ht))]
  exact le_add_of_nonneg_right (special_nn R o J)

end
end R65.Stop.Mixed
