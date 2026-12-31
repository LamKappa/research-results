import RP.SF165.Core.Params
import RP.SF165.Supply.Limits
import RP.SF167.Auction

/-! New C21 parameters for the v3 clock-independent auction.
The physical density test uses one half. The drift multiplier is p₀. -/
namespace R65.Sale
noncomputable section

abbrev r := Cfg.r
abbrev p := Cfg.p
abbrev ε := Cfg.ε
abbrev massCap := Cfg.vmax
abbrev quoteCap := Cfg.R
abbrev π := Cfg.phys
theorem r_pos : 0 < r := Cfg.r_pos
theorem p_pos : 0 < p := Cfg.p_pos
def J := p*r
theorem J_eq : J = p*r := rfl
theorem J_pos : 0 < J := mul_pos p_pos r_pos
theorem cap_pos : 0 < massCap := by norm_num [massCap,Cfg.vmax]
theorem phys_pos : 0 < π := by norm_num [π,Cfg.phys]
theorem phys_le : π ≤ 1 := by norm_num [π,Cfg.phys]

def units (h : ℕ) : ℕ := 2+2*10^24 + 4*h + 2*(h+1)*10^24
/-- Do not normalize the enormous final scale during kernel conversion.
The checked projection gives its exact value. -/
opaque frozen : {n : ℕ // n = units Supply.Grades.mStar} := ⟨_,rfl⟩
def M : ℕ := frozen.val
theorem M_eq : M = units Supply.Grades.mStar := frozen.property
def refundCap : ℚ := M
def tiny : ℚ := ε/(Supply.Grades.mStar+1:ℚ)
theorem M_two : 2 ≤ M := by rw [M_eq]; unfold units; omega
theorem M_pos : 0 < M := lt_of_lt_of_le (by decide : 0 < 2) M_two
theorem ref_min : 2 ≤ refundCap := by unfold refundCap; exact_mod_cast M_two
theorem ref_pos : 0 < refundCap := lt_of_lt_of_le (by norm_num) ref_min
theorem tiny_pos : 0 < tiny := div_pos Cfg.ε_pos (by positivity)
theorem ref_eq : refundCap = 2 + 2/ε + 4*Supply.Grades.mStar + 2/tiny := by
  have he (h : ℕ) :
      (units h:ℚ) = 2 + 2/ε + 4*h + 2/(ε/(h+1:ℚ)) := by
    unfold units ε Cfg.ε
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  rw [refundCap,M_eq]
  exact he _

end
end R65.Sale
