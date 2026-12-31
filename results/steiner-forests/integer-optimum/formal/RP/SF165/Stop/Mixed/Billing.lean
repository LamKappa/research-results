import RP.SF165.Stop.Mixed.Floor
import RP.SF165.Stop.Mixed.Buffer
import RP.SF165.Ledger.Service

/-! The aggregate bound is uniform over all mixed labels, including
those absent from the current sheet. Each row uses a single copy of the
surcharge for omitted second-group requests. -/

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


def outage (a : Season.Scene g P F h Y T) {p : Finset V → D} {n : ℕ} (plan : Rails.Schedule a p n)
    (i : Mask D) : ℚ := if i ∈ plan.split then 2 else 0

def base (g : Net V E D) (P F : Finset E) (h : History E) (s₀ : Mask D → ℚ)
    (z : Mask D → Rate.Action) (i : Mask D) (o : Occ V E) :=
  weightFee (weight g F o) + Cfg.r * floor g P F h z i o - s₀ i * (z i).v

def deposit (a : Season.Scene g P F h Y T) (z : Mask D → Rate.Action) (o : Occ V E)
    (J : Finset V) := (1-(z (letter g o)).hazard)*waiting a J o

def receipts (a : Season.Scene g P F h Y T) (z : Mask D → Rate.Action) (o : Occ V E) :=
  Ledger.credit a z o + (∑ J, passive a z J (letter g o)) +
    (∑ J, specialPay a z J o) + ∑ J, deposit a z o J

variable [DecidableEq D]

def ledger (a : Season.Scene g P F h Y T) (L : Supply.ListOf D) (s₀ : Mask D → ℚ)
    (z : Mask D → Rate.Action) {p : Finset V → D} {n : ℕ} (plan : Rails.Schedule a p n)
    (i : Mask D) (o : Occ V E) :=
  base g P F h s₀ z i o - Role.truePrice a L i (z i) +
    anchor a plan.other s₀ (activeTime a z) i + outage a plan i +
    receipts a z o + buffer a o + 10*Cfg.σ

def output (a : Season.Scene g P F h Y T) (L : Supply.ListOf D) (s₀ : Mask D → ℚ)
    (z : Mask D → Rate.Action) {p : Finset V → D} {n : ℕ} (plan : Rails.Schedule a p n) (o : Occ V E) :=
  ledger a L s₀ z plan (letter g o) o

omit [DecidableEq D] in
theorem contributions (a : Season.Scene g P F h Y T) (z : Mask D → Rate.Action) (i : Mask D) :
    total (timesOf g T i) (receipts a z) =
      total (timesOf g T i) (Ledger.credit a z) + ∑ J, Ledger.support a z J i := by
  let f (o : Occ V E) := Ledger.credit a z o + (∑ J, passive a z J i) +
    (∑ J, specialPay a z J o) + ∑ J, (1-(z i).hazard)*waiting a J o
  rw [total.eq (f:=receipts a z) (j':=f) (fun _ ho => by
    simp only [receipts,f,deposit,(mem_times.mp ho).2])]
  simp only [f,total.add,total.all,total.scale,total.amount a.clock,
    Ledger.support,sum_add_distrib,sum_mul]
  ring

omit [DecidableEq D] in
theorem cut_budget {n : ℕ} (plan : Rails.Schedule a p n) :
    (∑ i ∈ g.labels P h, outage a plan i*g.publicTime P h i) ≤ 12*Cfg.ε*g.bill F := by
  have he : (g.labels P h).filter (fun i => i ∈ plan.split) = plan.split := by
    rw [filter_mem_eq_inter,inter_eq_right.mpr plan.publicRow]
  simp only [outage,ite_mul,zero_mul,←sum_filter,he,←mul_sum]
  linarith only [plan.loss]

variable [Fintype E] [QCode V] [QCode E] [QCode D]
variable (R : Round a Z b key L s₀ τ z)
include R

variable {n : ℕ} (plan : Rails.Schedule a p n)

theorem row_budget (hi : i ∈ g.labels P h) (hm : mixed g P F i) :
    total (timesOf g T i) (output a L s₀ z plan) ≤
      income a key L s₀ z plan.other i +
      (outage a plan i*g.publicTime P h i + total (timesOf g T i) (buffer a) +
      10*Cfg.σ*g.publicTime P h i) := by
  rw [total.eq (f:=output a L s₀ z plan) (j':=ledger a L s₀ z plan i)
    (fun _ ho => by rw [output,(mem_times.mp ho).2])]
  unfold ledger base income background
  rw [total.add,total.add,total.add,total.add,total.add,total.sub,total.sub,total.add,
    total.scale,contributions]
  simp only [total.amount a.clock]
  linarith only [mul_le_mul_of_nonneg_left (floor_budget R hi hm) Cfg.r_pos.le]

theorem total_budget :
    (∑ i ∈ g.labels P h,if mixed g P F i then
      total (timesOf g T i) (output a L s₀ z plan) else 0) ≤
    (∑ i ∈ g.labels P h,if mixed g P F i then income a key L s₀ z plan.other i else 0) +
      (100000*Cfg.ε+40*Cfg.σ)*g.bill F := by
  let err (i : Mask D) := outage a plan i*g.publicTime P h i +
    total (timesOf g T i) (buffer a) + 10*Cfg.σ*g.publicTime P h i
  have he : (∑ i ∈ g.labels P h,err i) ≤ (100000*Cfg.ε+40*Cfg.σ)*g.bill F := by
    simp only [err,sum_add_distrib,←total.split a.clock]
    rw [←mul_sum,g.labels_sum a.history]
    have hy : g.volume h P ≤ g.bill F :=
      (g.vol_cover a.history g.nn (g.covers_true a.minimal.serves)).trans_eq (g.value_true F)
    linarith only [cut_budget plan,buffer_total a R.book.common,
      mul_le_mul_of_nonneg_right (grade_sub R.book.grade) (g.bill_nn F),
      mul_le_mul_of_nonneg_left hy (show 0 ≤ Cfg.σ by decide +kernel),
      mul_nonneg Cfg.ε_pos.le (g.bill_nn F),
      mul_nonneg (show 0 ≤ Cfg.σ by decide +kernel) (g.bill_nn F)]
  apply le_trans _ (add_le_add le_rfl he)
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  split
  next hm => exact row_budget R plan hi hm
  rw [zero_add]
  have ho : 0 ≤ outage a plan i := by unfold outage;split <;> norm_num
  exact add_nonneg (add_nonneg (mul_nonneg ho (g.public_nn ..))
    (total.nn fun _ _ => buffer_nn ..))
    (mul_nonneg (by decide +kernel) (g.public_nn ..))

end
end R65.Stop.Mixed
