import BOne.Dyadic
import BOne.LocalMoments

/-! Four signed exponents from §3.2 with no transcendental rounding.
Each check is on a block normalized to 10,000,000 bits. The actual
histogram is an integral multiple of this unit. -/
set_option autoImplicit false
set_option exponentiation.threshold 2000000
namespace BOne.Seven

def exponent (same pos : Bool) : ℤ :=
  if same then (if pos then 4061845 else -3247049)
  else (if pos then 4376540 else -3711739)

def cap (u v : Bool) (i : Kind) (n : ℕ) : Dyad :=
  (Dyad.frac (num u v i) (den u v i)).power 21 n

def combined (u v : Bool) :=
  (((cap u v 0 318470).mul (cap u v 1 1097360)).mul
    (cap u v 4 664160)).mul (cap u v 6 445640)

set_option maxHeartbeats 4000000 in
theorem checked (u v : Bool) : (combined u v).passes (exponent u v) = true := by
  revert u v;decide +kernel

noncomputable def rate (u v : Bool) (i : Kind) : ℝ :=
  (num u v i : ℝ) / (den u v i : ℝ)

theorem rate_nn (u v : Bool) (i : Kind) : 0 ≤ rate u v i := by
  unfold rate;positivity

theorem cap_le (u v : Bool) (i : Kind) {n : ℕ} (hn : n < 2^21) :
    rate u v i ^ n ≤ (cap u v i n).val :=
  (pow_le_pow_left₀ (rate_nn ..) (Dyad.frac_le _ _ (den_pos ..)) n).trans (Dyad.pow_le _ _ _ hn)

theorem joint {x y : ℝ} {a b : Dyad} (hx : 0 ≤ x) (xa : x ≤ a.val) (yb : y ≤ b.val) :
    x * y ≤ (a.mul b).val :=
  (mul_le_mul_of_nonneg_left yb hx).trans
    ((mul_le_mul_of_nonneg_right xa b.val_nn).trans (a.mul_le b))

theorem unit_rate (u v : Bool) :
    rate u v 0 ^ 318470 * rate u v 1 ^ 1097360 * rate u v 4 ^ 664160 *
        rate u v 6 ^ 445640 ≤ (2:ℝ)^exponent u v := by
  have h (i : Kind) (n : ℕ) := pow_nonneg (rate_nn u v i) n
  refine le_trans ?_ (Dyad.certified _ _ (checked u v))
  unfold combined
  exact joint (mul_nonneg (mul_nonneg (h ..) (h ..)) (h ..))
    (joint (mul_nonneg (h ..) (h ..))
      (joint (h ..) (cap_le u v 0 (by decide)) (cap_le u v 1 (by decide)))
      (cap_le u v 4 (by decide))) (cap_le u v 6 (by decide))

end BOne.Seven
