import DD.Budget.Time
import DD.Budget.Average
/-! Densities in logarithmic time. Index i counts powers of p beyond
the Jacobian. All scalar integrations are exact. -/
namespace DD.Budget
open Price Clock
noncomputable section

def areaValue : ℕ → ℕ → ℝ
  | i,0 => (1-s^(i+1))/(i+1:ℕ)
  | i,j+1 => areaValue i j - areaValue (i+1) j
termination_by _ j => j

def tailValue : ℕ → ℕ → ℝ
  | i,0 => s^(i+1)/(i+1:ℕ)
  | i,j+1 => tailValue i j - tailValue (i+1) j
termination_by _ j => j

def density (i j : ℕ) (t : ℝ) := (p t)^(i+1)*(q t)^j

theorem density_zero (i : ℕ) : density i 0 = decay ((i+1:ℕ):ℝ) := by
  funext t;rw [density,decay_nat,pow_zero,mul_one]

theorem density_diff (i j : ℕ) : density i (j+1) = density i j - density (i+1) j := by
  funext t;simp only [density,Pi.sub_apply,pow_succ,q];ring

theorem sums (i j : ℕ) :
    early (density i j) = areaValue i j ∧ late (density i j) = tailValue i j := by
  induction j generalizing i with
  | zero =>
    have hp : (0:ℝ) < ↑(i+1:ℕ) := by positivity
    rw [density_zero,early_price (F_formula hp),late_price (I_formula hp),areaValue,tailValue,
      Price.F,Price.I,decay_nat,p_cut]
    exact ⟨rfl,rfl⟩
  | succ j ih =>
    rw [density_diff,map_sub,map_sub,areaValue,tailValue,(ih i).1,(ih i).2,(ih (i+1)).1,
      (ih (i+1)).2]
    exact ⟨rfl,rfl⟩

theorem early_plain : early p = h := by
  have e : density 0 0 = p := by funext t;simp [density]
  rw [←e,(sums 0 0).1];simp [areaValue,h]

theorem late_plain : late p = s := by
  have e : density 0 0 = p := by funext t;simp [density]
  rw [←e,(sums 0 0).2];simp [tailValue]

theorem book1 : early (density 0 1) = h^2/2 := by
  rw [(sums ..).1];norm_num [areaValue,h,s]
theorem book2 : early (density 0 2) = tau+L := by
  rw [(sums ..).1];norm_num [areaValue,h,s,tau,L]
theorem book3 : early (density 0 3) = L := by
  rw [(sums ..).1];norm_num [areaValue,h,s,L]
theorem book4 : early (density 1 2) = tau := by
  rw [(sums ..).1];norm_num [areaValue,h,s,tau,L]
theorem bill1 : early (density 1 3) = E := by
  rw [(sums ..).1];norm_num [areaValue,h,s,E,L]
theorem bill2 : early (density 2 3) = E₂ := by
  rw [(sums ..).1];norm_num [areaValue,h,s,E,E₂,L]
theorem bill3 : early (density 3 3) = E₃ := by
  rw [(sums ..).1];norm_num [areaValue,h,s,E,E₂,E₃,L]

theorem nt0 : late (density 1 0) = δ := by
  rw [(sums ..).2];norm_num [tailValue,s,δ]
theorem nt1 : late (density 1 1) = e := by
  rw [(sums ..).2];norm_num [tailValue,s,e,δ,δ₃]
theorem nt2 : late (density 1 2) = e₃ := by
  rw [(sums ..).2];norm_num [tailValue,s,e₃,e,δ,δ₃]
theorem nt3 : late (density 1 3) = e₄ := by
  rw [(sums ..).2];norm_num [tailValue,s,e₄,e₃,e,δ,δ₃]
theorem nt5 : late (density 0 5) = s - reserve := by
  rw [(sums ..).2];norm_num [tailValue,s,reserve,h]

end
end DD.Budget
