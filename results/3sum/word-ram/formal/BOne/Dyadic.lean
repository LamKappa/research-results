import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
Kernel-evaluated, upward dyadic arithmetic for the paper's large
integer-power comparisons. All rounding is monotone. Nothing in this
module is an instruction of the Word RAM program.
-/
set_option autoImplicit false
namespace BOne

structure Dyad where
  mant : ℕ
  expo : ℤ

namespace Dyad
def unit : Dyad := ⟨1,0⟩
def frac (n d : ℕ) : Dyad := ⟨n*2^96/d+1,-96⟩
def upper (v k : ℕ) := if k = 0 then v else v / (2^k) + 1
def mul (x y : Dyad) : Dyad :=
  let v := x.mant*y.mant
  let k := v.log2 - 96
  ⟨upper v k, x.expo + y.expo + k⟩

def power (x : Dyad) : ℕ → ℕ → Dyad
  | 0, _ => unit
  | fuel+1,n =>
      let z := power x fuel (n/2)
      if n%2 = 0 then mul z z else mul (mul z z) x

def passes (x : Dyad) (target : ℤ) : Bool :=
  decide (x.mant ≤ 2^97 ∧ x.expo + 97 ≤ target)

noncomputable def val (x : Dyad) : ℝ := x.mant * (2:ℝ)^x.expo

theorem val_nn (x : Dyad) : 0 ≤ x.val := mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg (by norm_num) _)

private theorem up (v d : ℕ) (hd : 0 < d) :
    (v:ℝ) ≤ (((v/d+1:ℕ):ℝ))*d := by
  exact_mod_cast (show v < v/d*d+d from Nat.lt_div_mul_add hd).le.trans_eq (by ring)

theorem frac_le (n d : ℕ) (hd : 0 < d) : (n:ℝ)/d ≤ (frac n d).val := by
  have h := up (n*2^96) d hd
  rw [val,frac]
  simp only [zpow_neg,zpow_ofNat]
  rw [div_le_iff₀ (by positivity),mul_right_comm,← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using h

theorem mul_le (x y : Dyad) : x.val*y.val ≤ (x.mul y).val := by
  let v := x.mant*y.mant
  let k := v.log2 - 96
  have h : (v:ℝ) ≤ ((upper v k):ℝ)*(2:ℝ)^k := by
    by_cases hk : k = 0
    · simp [hk,upper]
    · simpa only [upper,ite_eq_right hk,Nat.cast_pow,Nat.cast_ofNat] using up v (2^k) (by positivity)
  calc
    _ = (v:ℝ) * (2:ℝ)^(x.expo+y.expo) := by
      rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
      unfold val v
      push_cast
      ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right h (zpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (x.expo+y.expo))).trans_eq
      change _ = ((upper v k):ℝ) * (2:ℝ)^(x.expo+y.expo+(k:ℤ))
      conv_rhs => rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast]
      ring

theorem pow_le (x : Dyad) (f n : ℕ) (h : n < 2^f) :
    x.val^n ≤ (x.power f n).val := by
  induction f generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [hn,power,unit,val]
  | succ f ih =>
    rw [pow_succ] at h
    have ht := ih (n/2) (by omega)
    let z := x.power f (n/2)
    have hs : x.val^(n/2*2) ≤ (z.mul z).val := by
      rw [pow_mul,pow_two]
      exact (mul_self_le_mul_self (pow_nonneg x.val_nn _) ht).trans (mul_le z z)
    rw [power]
    split
    · exact (congrArg (fun t => x.val^t) (show n = n / 2 * 2 by omega)).trans_le hs
    · calc
        _ = x.val^(n/2*2) * x.val := by rw [←pow_succ];congr 1;omega
        _ ≤ _ := (mul_le_mul_of_nonneg_right hs x.val_nn).trans (mul_le _ _)

theorem certified (x : Dyad) (a : ℤ) (h : x.passes a = true) :
    x.val ≤ (2:ℝ)^a := by
  obtain ⟨hm,he⟩ := of_decide_eq_true h
  have hv : (x.mant:ℝ) ≤ (2:ℝ)^97 := by exact_mod_cast hm
  have hh := mul_le_mul_of_nonneg_right hv (zpow_nonneg (by norm_num : (0:ℝ) ≤ 2) x.expo)
  refine hh.trans ?_
  rw [mul_comm,← zpow_natCast (2:ℝ) 97,← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
  exact zpow_le_zpow_right₀ (by norm_num) (by simpa using he)

end Dyad
end BOne
