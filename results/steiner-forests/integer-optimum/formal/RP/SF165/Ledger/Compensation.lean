import RP.SF165.Ledger.PhysicalMiss
import RP.SF165.Ledger.Desk

namespace R65.Ledger
noncomputable section
open R67 R67.Net Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {P F : Finset E} {h : History E}
    {b : Supply.ListOf D} {i j : Mask D} {d : D}
    {s w : Mask D → ℚ} {τ : ℚ}

open Supply.Grades (visits indexAt)
open Supply (sheets sheets_nonempty)
open Coverage

def feeCap (N Z : ℚ) (x : Exposure) :=
  (2+Cfg.w)*(Z-N) - x.award + (8/10^7:ℚ)*Z

def missCost : ℚ := 10^14
theorem cost_pos : 0 < missCost := by norm_num [missCost]

theorem range_loss (hh : g.Progress P g.cost h) :
    average (List.range visits) (slice g P h) ≤ Cfg.ε*g.volume h P := by
  rw [average_on,List.length_range,← List.sum_toFinset _ List.nodup_range,List.toFinset_range,
    div_le_iff₀ (Nat.cast_pos.mpr Supply.Grades.positive),mul_comm Cfg.ε,mul_assoc,mul_comm Cfg.ε,
    Supply.Grades.sweep_mass,mul_one]
  exact slices_disjoint hh

variable [DecidableEq D] [QCode D]
def missFee (g : Net V E D) (P F : Finset E) (h : History E) (x : Exposure)
    (j : ℕ) (z : Tickets.Page (Mask D) D) :=
  feeCap (g.volume h P) (g.bill F) x + 10*(Cfg.ε*g.bill F) +
    missCost * (Cfg.ε*g.bill F + slice g P h j + deficit g P h (indexAt j) z)

def groupFee (g : Net V E D) (P F : Finset E) (h : History E) (x : Exposure) (j : ℕ) :=
  feeCap (g.volume h P) (g.bill F) x + 10*(Cfg.ε*g.bill F) +
    missCost * (2*Cfg.ε*g.bill F + slice g P h j)

variable [Fintype E] (hh : g.Progress P g.cost h) (hf : g.Minimal P F)
include hh hf

theorem group_cost (x : Exposure) (j : ℕ) :
    average (sheets g P h (indexAt j)) (missFee g P F h x j) ≤ groupFee g P F h x j := by
  have ht := (g.vol_cover hh g.nn (g.covers_true hf.serves)).trans_eq (g.value_true _)
  unfold missFee groupFee
  rw [average_plus,average_flat (sheets_nonempty hh j),← average_mul,average_plus,
    average_flat (sheets_nonempty hh j)]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ cost_pos.le
  linarith only [deficit_bound hh (next_positive j),mul_le_mul_of_nonneg_left ht Cfg.ε_pos.le]

theorem horizon (x : Exposure) :
    average (List.range visits) (fun j =>
      average (sheets g P h (indexAt j)) (missFee g P F h x j)) ≤
      required (g.volume h P) (g.bill F) x := by
  have hl : 0 < (List.range visits).length := by rw [List.length_range];exact Supply.Grades.positive
  refine (average_mono (fun j _ => group_cost hh hf x j)).trans ?_
  unfold groupFee
  rw [average_plus,average_flat hl,← average_mul,average_plus,average_flat hl]
  have ht := (g.vol_cover hh g.nn (g.covers_true hf.serves)).trans_eq (g.value_true _)
  have he := (range_loss hh).trans (mul_le_mul_of_nonneg_left ht Cfg.ε_pos.le)
  unfold missCost feeCap required Cfg.ε at *
  linarith only [he,g.bill_nn F]

def fees (hh : g.Progress P g.cost h) (F : Finset E) (x : Exposure) (z : (Supply.spread hh d).Idx) :=
  missFee g P F h x z.1.val ((sheets g P h (indexAt z.1.val)).get z.2)

theorem in_budget (x : Exposure) (d : D) :
    Supply.averageLevel (Supply.spread hh d) id (fees (d:=d) hh F x) ≤
      required (g.volume h P) (g.bill F) x := by
  have hu := horizon hh hf x
  unfold Supply.averageLevel
  simp only [id_eq]
  rw [Pricing.Levels.mean_eq (Supply.spread hh d) (fees (d:=d) hh F x)]
  rw [R67.Parcel.avg_range] at hu
  exact hu

end
end R65.Ledger
