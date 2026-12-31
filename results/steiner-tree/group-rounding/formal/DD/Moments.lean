import Mathlib.Analysis.Calculus.Deriv.Pow
import DD.Integral
import DD.Constants
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.LinearCombination

namespace DD.Price
open Clock Finset
noncomputable section

/-- In t coordinates the early interval is [0,cut]. -/
def cut := -Real.log s
def p (t : ℝ) := decay 1 t
def q (t : ℝ) := 1-p t
def I (a : ℝ) := decay a cut / a
def F (a : ℝ) := (1-decay a cut)/a
def G (a : ℝ) := (F a-decay a cut * cut)/a
def J (a : ℝ) := (2*G a-decay a cut * cut^2)/a

theorem cut_pos : 0 < cut := neg_pos.mpr (Real.log_neg s_bounds.1 s_bounds.2)
@[simp] theorem peak : Real.exp (-cut) = s := by rw [cut,neg_neg, Real.exp_log s_bounds.1]
@[simp] theorem cut_exp : Real.exp cut = 250/43 := by
  rw [cut,Real.exp_neg, Real.exp_log s_bounds.1];norm_num [s]
@[simp] theorem p_cut : p cut = s := by simp [p,decay]
theorem p_pos (t : ℝ) : 0 < p t := decay_pos .. 
theorem p_le {t : ℝ} (ht : 0 ≤ t) : p t ≤ 1 := decay_le zero_le_one ht
theorem p_mono : Antitone p := by
  intro x y le; simp [p,decay,le]
theorem early_p {t : ℝ} (ht : t ≤ cut) : s ≤ p t := p_cut ▸ p_mono ht
theorem late_p {t : ℝ} (ht : cut ≤ t) : p t ≤ s := p_cut ▸ p_mono ht
theorem q_pos {t : ℝ} (ht : 0 ≤ t) : 0 ≤ q t := sub_nonneg.mpr (p_le ht)

theorem decay_nat (n : ℕ) (t : ℝ) : decay n t = p t ^ n := by
  simp only [p,decay, one_mul,← Real.exp_nat_mul,mul_neg]

theorem power {a : ℝ} {n d : ℕ} (eq : d*a = (n:ℝ)) :
    (decay a cut)^d = s^n := by
  rw [← peak]
  unfold decay
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul, mul_neg,← mul_assoc,eq,mul_neg]

set_option maxHeartbeats 800000 in
theorem cut_lower : 176026 / 100000 < cut := by
  let z : ℝ := 176026/800000
  have lo : 0 ≤ z := by norm_num [z]
  have up : z ≤ 1 := by norm_num [z]
  have e := Real.exp_bound' (n:=7) lo up (by decide)
  rw [← Real.exp_lt_exp,cut_exp,show (176026/100000:ℝ) = (8:ℕ)*z by norm_num [z],
    Real.exp_nat_mul]
  apply lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le e 8)
  norm_num [sum_range_succ,Nat.factorial,z]

set_option maxHeartbeats 800000 in
theorem cut_upper : cut < 176027 / 100000 := by
  let z : ℝ := 176027/800000
  have lo : 0 ≤ z := by norm_num [z]
  have e := Real.sum_le_exp_of_nonneg lo 7
  rw [← Real.exp_lt_exp,cut_exp,show (176027/100000:ℝ) = (8:ℕ)*z by norm_num [z],
    Real.exp_nat_mul]
  have p0 : 0 ≤ ∑ m ∈ Finset.range 7, z ^ m / m.factorial := by
    exact sum_nonneg (fun _ _ => by positivity)
  apply lt_of_lt_of_le _ (pow_le_pow_left₀ p0 e 8)
  norm_num [sum_range_succ,Nat.factorial,z]

variable {a : ℝ}
theorem I_formula (ha : 0 < a) : Tail cut (decay a) (I a) := tail_decay ha _

theorem F_formula (ha : 0 < a) : Area 0 cut (decay a) (F a) := by
  have r := (tail_decay ha 0).area (tail_decay ha cut)
  rw [decay_start,← sub_div] at r
  exact r

theorem G_formula (ha : 0 < a) : Area 0 cut (fun t => t*decay a t) (G a) := by
  refine ⟨fun t => (1/a+t)*decay a t/a,fun t => ?_,?_⟩
  · have e := (((hasDerivAt_id' t).const_add (1/a)).mul (decay_deriv a t)).div_const a
    convert e using 1
    field_simp
    ring
  · simp only [decay_start]
    unfold G F
    ring

theorem J_formula (ha : 0 < a) : Area 0 cut (fun t => t^2*decay a t) (J a) := by
  refine ⟨fun t => (2*(1/a+t)/a+t^2)*decay a t/a,fun t => ?_,?_⟩
  · have d := (((hasDerivAt_id' t).const_add (1/a)).const_mul 2).div_const a
    have e := ((d.add ((hasDerivAt_id' t).pow 2)).mul (decay_deriv a t)).div_const a
    convert e using 1
    norm_num
    field_simp
    ring
  · simp only [decay_start]
    unfold J G F
    ring
end
end DD.Price
