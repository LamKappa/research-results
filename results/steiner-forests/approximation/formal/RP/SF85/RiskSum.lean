import RP.SF85.Risk
namespace R85
noncomputable section
open Finset
open scoped Classical
variable {V E D : Type} [DecidableEq E] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P F G : Finset E} {w : E → ℚ} {h : History E}
    {Y s t : ℚ} {x y : V} {i : E} {d e : D} {S U W B : Finset V}
    {A Z L K : Finset (TrialID V E)} {p : V → ℚ}
variable {r q z : Era V E} {T : Finset (Era V E)}

namespace Era
variable {C : Finset V}
variable [Fintype D] {σ : Mask D}
variable (hc : ActualClock g P F h Y T)
variable {J J' : Finset V}
variable {l : Shift} {m : Finset V → ℕ}


theorem age_nn (g : Net V E D) (P F : Finset E)
    (T : Finset (Era V E)) (J : Finset V) : 0 ≤ age g P F T J :=
  sum_nonneg (fun r _ => r.pos.le)

include hc
theorem time_bill (J : Finset V) :
    (∑ r ∈ T, risk g P F T r J * r.len) ≤
      ε*load g P F T J + 2*ε*age g P F T J := by
  have ha := age_nn g P F T J
  have h1 := time_prefix hc (mul_nonneg eps_pos.le ha)
  have h2 := time_prefix hc (mul_nonneg (pow_nonneg side_pos.le widePeriods) ha)
  have h3 := mul_le_mul_of_nonneg_left h2 (one_div_nonneg.mpr limit_pos.le)
  have he : 1/(limit:ℚ) * (side^widePeriods * age g P F T J) = ε*age g P F T J := by
    rw [← bound_scale,← mul_assoc,← mul_assoc]
    rw [one_div,mul_comm (limit:ℚ)⁻¹,mul_assoc ε,inv_mul_cancel₀ limit_pos.ne',mul_one]
  rw [he] at h3
  rw [sum_filter] at h1
  rw [mul_sum,sum_filter] at h3
  unfold load
  simp only [risk,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,mul_assoc,mul_sum]
  linarith only [h1,h3]

omit hc in
theorem group_reserve (g : Net V E D) (P F : Finset E)
    (T : Finset (Era V E)) (r : Era V E) :
    (∑ C ∈ clusters g r, reserve g P F T r C * r.len) ≤
    ∑ J, risk g P F T r J * r.len := by
  unfold reserve
  simp only [sum_mul]
  rw [sum_fiberwise_eq_sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
    mul_nonneg (risk_nn _ _ _ _ _ _) r.pos.le)

theorem total_reserve (hf : g.Minimal P F) (hh : g.Progress P g.cost h) :
    (∑ r ∈ T, ∑ C ∈ clusters g r, reserve g P F T r C * r.len) ≤ 2*ε*g.bill F := by
  have h1 := sum_le_sum (s:=T) (fun r _ => group_reserve g P F T r)
  rw [sum_comm (s:=T) (t:=univ)] at h1
  have h2 := sum_le_sum (s:=univ) (fun J _ => time_bill hc J)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h2
  linarith only [h1,h2,mul_le_mul_of_nonneg_left (total_load hc hf hh) eps_pos.le,
    mul_le_mul_of_nonneg_left (total_ages hc hf hh) eps_pos.le]

end Era
end
end R85

