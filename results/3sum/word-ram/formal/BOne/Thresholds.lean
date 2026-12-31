import BOne.Rounding
import Word3.RankThreshold

/-!
The earlier W1 requirement that the whole high-plus-band space fit in n
does not hold here. Only the high space needs to fit for the terminal
minor threshold. We use the old inequality with the entire low dimension
in its last argument. The actual position cut is retained separately
for the constant-occupancy conclusion.
-/
set_option autoImplicit false
namespace BOne.Size
open Seven Word3.Rank
variable {p m s q n k B κ d : ℕ}

theorem prefix_length (m s : ℕ) : high m s + middle m s = unit*m*s := by
  unfold high middle highBits siteBits unit
  ring

theorem total_length (m s : ℕ) :
    2*high m s + (middle m s + rest m s) = unit*m*s*2 := by
  unfold high middle rest highBits siteBits unit
  ring

namespace Fits
variable (h : Fits p m s q n)
include h

theorem primeSize : 512 ≤ p := by
  by_contra! ht
  have hm : p ≤ 2^9 := by omega
  have he : digits p ≤ 9 := (Nat.clog_le_iff_le_pow (by decide)).mpr hm
  have := h.width;omega

theorem dimensions : Dimensions p n (high m s) 0 (middle m s + rest m s) (largest p m s) q := by
  refine ⟨h.primeSize,by rw [add_zero];exact h.high_small,
    h.low_small.trans (Nat.le_self_pow (by decide) _),?_,h.lower,h.pos⟩
  rw [add_zero,total_length,largest,pow_mul p _ 2]

theorem threshold (hk : 3*q ≤ k) (hκ : 0 < κ) (hb : 2 ≤ B)
    (hd : B^d ≤ 4*n^κ) (hlarge : digitThreshold κ k ≤ n) :
    Threshold p d k (high m s) (middle m s) (rest m s) n := by
  simpa only [Threshold,zero_add] using h.dimensions.threshold h.npos hk hκ hb hd hlarge

theorem moderate : largest p m s ≤ n^2 := by
  apply (Nat.pow_le_pow_iff_left h.pos.ne').mp
  apply h.upper.trans
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (Nat.zero_lt_of_lt h.npos)
  have := h.large;omega

theorem extra (hk : 7*q ≤ k) :
    n^(k+7) ≤ (largest p m s)^k := by
  apply (Nat.pow_le_pow_iff_left h.pos.ne').mp
  calc
    _ = n^((k+7)*q) := (pow_mul _ _ _).symm
    _ ≤ n^((q+1)*k) := by
      apply Nat.pow_le_pow_right (Nat.zero_lt_of_lt h.npos)
      rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_comm k]
      omega
    _ = (n^(q+1))^k := pow_mul _ _ _
    _ ≤ ((largest p m s)^q)^k := Nat.pow_le_pow_left h.lower k
    _ = _ := by rw [←pow_mul,←pow_mul,Nat.mul_comm q]

theorem middle_score (hk : 7*q ≤ k) (hκ : 0 < κ) (hb : 2 ≤ B)
    (hd : B^d ≤ 4*n^κ) (hlarge : digitThreshold κ k ≤ n) :
    8^(high m s + middle m s)*p^(high m s + middle m s)*initialB n (d+1) k <
      p^((high m s + middle m s)*k) := by
  have hn := h.npos
  have he : 8^(high m s + middle m s) ≤ n :=
    (Nat.pow_le_pow_right (by decide) (by omega : high m s + middle m s ≤
       high m s + (0+(middle m s+rest m s)))).trans h.dimensions.growth
  have hbin : (d+1).choose k ≤ n :=
    (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_right (by omega)
      (by omega : k ≤ 2*k)).trans (digit_power_le hb hκ hd hlarge))
  have three : 3 ≤ n^2 := (by decide : 3 ≤ (2:ℕ)^2).trans (Nat.pow_le_pow_left hn _)
  rw [prefix_length] at he ⊢
  calc
    _ ≤ (n*n^2)*(n^2*n^k*n) :=
      Nat.mul_le_mul (Nat.mul_le_mul he h.moderate)
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ three) hbin)
    _ = n^(k+6) := by rw [pow_add];ring
    _ < n^(k+7) := Nat.pow_lt_pow_right hn (by omega)
    _ ≤ _ := (h.extra hk).trans_eq (pow_mul p (unit*m*s) k).symm

end Fits
end BOne.Size
