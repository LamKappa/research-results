import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace DD
noncomputable section

def beta : ℝ := 23 / 18 - 1 / 100000000000
theorem beta_gt : 1 < beta := by norm_num [beta]
theorem beta_pos : 0 < beta := zero_lt_one.trans beta_gt
theorem beta_lt : beta < 23/18 := by norm_num [beta]

namespace Price
def s : ℝ := 43/250
def h := 1-s
def L := h^4 / 4
def tau := h^3 / 3 - L
def E := L - h^5/5
def E₂ := E - h^5/5 + h^6/6
def E₃ := E₂ - h^5/5 + h^6/3 - h^7/7
def B := h + h^2/2 + tau
def δ := s^2/2
def δ₃ := s^3/3
def e := δ - δ₃
def e₃ := e - δ₃ + s^4/4
def e₄ := e₃ - δ₃ + s^4/2 - s^5/5
def D := δ + e
def m := 5/18 - s - L
def cherry := (23/18 - B + tau - δ)/2
def Imax : ℝ := 64 / 1000
def margin : ℝ := 1 / 250000
def turn : ℝ := 40 / 1000
def turn' : ℝ := 45 / 1000
def ξ : ℝ := 19 / 1000
def reserve := s - (1-h^6)/6
def both := s^2 - s^3 + s^4/4
def limit := max Imax (max reserve (Imax+both-(Imax-δ)/3))
def full4 := 4*δ - 4*δ₃ + s^4/4

theorem s_bounds : 0 < s ∧ s < 1 := by norm_num [s]
theorem h_bounds : 0 < h ∧ h < 1 := by norm_num [s,h]
theorem late : 0 < e₄ ∧ e₄ < e₃ ∧ e₃ < e ∧ e < δ ∧ δ < Imax ∧ Imax < s := by
  norm_num [e₄,e₃,e,δ,δ₃,Imax,s]
theorem early : 0 < E₃ ∧ E₃ < E₂ ∧ E₂ < E ∧ E < L ∧ 0 < tau ∧ tau < L := by
  norm_num [E₃,E₂,E,tau,L,h,s]

theorem window : 396/10000 < E ∧ E < 40/1000 ∧ 155/10000 < E₂ ∧ 2*ξ < E ∧
    (5/100)*(7*E+13*ξ)/3 < 1/100 ∧ (5/100)*(4*E+10*ξ)/3 < 1/100 := by
  norm_num [s,h,E,E₂,L,ξ]

theorem reserve_lower : δ+both+ξ < reserve ∧ 2*δ < reserve ∧ 1-h*h ≤ 1/3 ∧ e < ξ := by
  norm_num [δ,δ₃,e,both,ξ,reserve,s,h]

theorem turn_lower : turn ≤ s-limit-reserve ∧ turn' ≤ s-2*reserve ∧
    turn' ≤ (s-limit)/2 ∧ turn ≤ s-limit-2*δ := by
  norm_num [turn,turn',limit,Imax,δ,both,reserve,h,s,max_def]

theorem cross_lower : 50/1000 ≤ full4-δ₃ ∧ 29/1000 ≤ 78/100*(full4-δ) ∧
    2*s ≤ 2/3 ∧ 78/100*(1/2+2*s) ≤ 2/3 ∧ 54/100*(1+s) ≤ 2/3 ∧ 2*e ≤ D := by
  norm_num [s,δ,δ₃,full4,e,D]

theorem extra_lower : 3*e < E ∧ 87/10*e < L ∧ 13/1000 < e ∧ 115/10000 < e₃ ∧
    219/10000 < e₃+e₄ := by norm_num [s,h,L,E,δ,δ₃,e,e₃,e₄]

/-- Corrected long-stem allowance in §8.4. -/
theorem stacked : D+(e+e₃)+(e+2*e₃) = 88935065792/1000000000000 ∧
    D+(e+e₃)+(e+2*e₃) < 1/10 := by norm_num [s,δ,δ₃,e,e₃,D]

theorem angle_cap : h+L+2*Imax+1611014597/46875000000+(1/10)/2+2*turn'+e₃+1/1000 < 23/18 := by
  norm_num [s,h,L,Imax,turn',e₃,e,δ,δ₃]

theorem chain_margin : 1/100000000000 < margin/600/21/7 := by norm_num [margin]

def offset : ℕ := 10000000000000
def η : ℝ := 1/1000000000000
def scales : ℝ := 1+4/(offset:ℝ)
theorem scales_pos : 0 < scales := by norm_num [scales,offset]
theorem strict : (beta+η)*scales < 23/18 := by norm_num [beta,η,scales,offset]

theorem rounding : beta * (1 + (2/3:ℝ)*η + η/20) ≤ beta+η := by norm_num [beta,η]

theorem original {T Q P A : ℝ} 
    (offset_cost : Q ≤ scales*T) (group_cost : P ≤ (1 + (2/3:ℝ)*η + η/20)*Q)
    (qnn : 0 ≤ Q) (price : A ≤ beta*P) : A ≤ ((beta+η)*scales)*T := by
  have positive : 0 ≤ beta+η := by norm_num [beta,η]
  calc
    _ ≤ beta * ((1 + (2/3:ℝ)*η + η/20)*Q) :=
      price.trans (mul_le_mul_of_nonneg_left group_cost beta_pos.le)
    _ ≤ (beta+η)*Q := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right rounding qnn
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left offset_cost positive
end Price
end
end DD
