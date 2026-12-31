import BOne.MomentBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! From verified natural-number identities to the two local expected
rates. Both signs and both sorts of shift have the same histogram. -/
noncomputable section
set_option autoImplicit false
set_option exponentiation.threshold 2000000
namespace BOne.Seven
open Finset
open scoped BigOperators

def base (p : Bool) : ℝ := if p then 2 else 1/2
theorem base_pos (p : Bool) : 0 < base p := by cases p <;> norm_num [base]

theorem weight_eq (p : Bool) (a b : Pattern) (r : S) :
    (weight p (cross a b r) : ℝ) = (scale p : ℝ) * (base p)^cross a b r := by
  cases p
  · have e : weight false (cross a b r) * 2^cross a b r = 16 :=
      Nat.div_mul_cancel (pow_dvd_pow 2 (num_le _ _ _) : 2^cross a b r ∣ 2^4)
    have w : (weight false (cross a b r):ℝ) * 2^cross a b r = 16 := by exact_mod_cast e
    rw [base,scale]
    simp only [Bool.false_eq_true,ite_false,Nat.cast_ofNat,div_pow,one_pow,←mul_div_assoc,
      mul_one]
    exact (eq_div_iff (by positivity)).mpr w
  · simp [weight,scale,base]

theorem same_avg (p : Bool) (a : Pattern) :
    (𝔼 r : S, base p^cross a a r) = rate true p a.1 := by
  have h : (∑ r, (weight p (cross a a r):ℝ)) * (den true p a.1:ℝ) =
      7 * (scale p:ℝ) * (num true p a.1:ℝ) := by exact_mod_cast same p a
  simp_rw [weight_eq,←mul_sum] at h
  rw [Fintype.expect_eq_sum_div_card,slots,rate]
  have hs : 0 < (scale p:ℝ) := by cases p <;>norm_num [scale]
  have hd : 0 < (den true p a.1:ℝ) := Nat.cast_pos.mpr (den_pos ..)
  rw [div_eq_div_iff (by positivity) hd.ne']
  apply mul_left_cancel₀ hs.ne'
  push_cast
  linear_combination h

theorem changed_avg (p : Bool) (a : Pattern) (r : S) :
    (∑ b : Pattern, (per b.1:ℝ)*base p^cross a b r * (tilt p b.1:ℝ)) =
       (width:ℝ) * rate false p a.1 * (tilt p a.1:ℝ) := by
  have h : (∑ b : Pattern, (per b.1:ℝ)*(weight p (cross a b r):ℝ) * (tilt p b.1:ℝ)) *
      (den false p a.1:ℝ) =
      (width:ℝ) * scale p * (num false p a.1:ℝ) * (tilt p a.1:ℝ) := by
    exact_mod_cast changed p a r
  have e (b : Pattern) : (per b.1:ℝ)*(weight p (cross a b r):ℝ)*(tilt p b.1:ℝ) =
      (scale p:ℝ) * (per b.1 * base p^cross a b r * tilt p b.1) := by
    rw [weight_eq]; ring
  simp_rw [e,←mul_sum] at h
  have hs : 0 < (scale p:ℝ) := by cases p <;>norm_num [scale]
  have hd : 0 < (den false p a.1:ℝ) := Nat.cast_pos.mpr (den_pos ..)
  unfold rate
  rw [← mul_div_assoc,div_mul_eq_mul_div,eq_div_iff hd.ne']
  apply mul_left_cancel₀ hs.ne'
  linear_combination h

theorem product_family (f : Kind → ℝ) :
    ∏ a : Pattern, f a.1 = (∏ i : Kind, f i)^7 := by
  rw [Fintype.prod_prod_type]
  simp only [prod_const,card_univ,slots,prod_pow]

theorem product_four (a b c d : ℝ) :
    (∏ i : Kind, bySize a b c d i) = a*b^3*c^2*d^2 := by
  simp [Kind,Fin.prod_univ_succ,bySize]
  ring

private theorem table_pow (f : Kind → ℝ) (a b c d : ℕ) (i : Kind) :
    f (bySize (0:Kind) 1 4 6 i) ^ bySize a b c d i =
      bySize (f 0 ^ a) (f 1 ^ b) (f 4 ^ c) (f 6 ^ d) i := by
  fin_cases i <;> rfl

theorem type_rate (u v : Bool) (i : Kind) :
    rate u v i ^ per i =
    bySize (rate u v 0^955410) (rate u v 1^1097360)
      (rate u v 4^996240) (rate u v 6^668460) i := by
  have h (a : Kind) : ∀ b : Kind, bySize 0 1 4 6 a = b.val →
      ∀ u v : Bool, num u v a = num u v b ∧ den u v a = den u v b := by
    revert a;decide +kernel
  let g := bySize (0:Kind) 1 4 6 i
  have hg : bySize 0 1 4 6 i = g.val := by
    unfold g;revert i;decide +kernel
  obtain ⟨hn,hd⟩ := h i g hg u v
  rw [rate,hn,hd]
  change rate u v g ^ per i = _
  exact table_pow (rate u v) 955410 1097360 996240 668460 i

theorem product_bound (u v : Bool) (k : ℕ) :
    (∏ i : Pattern, rate u v i.1 ^ counts k i) ≤
      ((2:ℝ)^exponent u v)^(21*k) := by
  have e : (∏ i : Pattern, rate u v i.1 ^ counts k i) =
      (rate u v 0 ^ 318470 * rate u v 1 ^ 1097360 * rate u v 4 ^ 664160 *
        rate u v 6 ^ 445640)^(21*k) := by
    simp only [counts,pow_mul,prod_pow]
    rw [product_family (fun i => rate u v i ^ per i)]
    simp_rw [type_rate,product_four]
    congr 1
    simp only [mul_pow,←pow_mul]
  rw [e]
  exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg (mul_nonneg
    (pow_nonneg (rate_nn ..) _) (pow_nonneg (rate_nn ..) _))
    (pow_nonneg (rate_nn ..) _)) (pow_nonneg (rate_nn ..) _)) (unit_rate u v) _

end BOne.Seven
