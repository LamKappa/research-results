import RP.Tempo.Frames
namespace Tempo
/-! Reduced fraction bit widths grow additively in a sum or product,
including the case of a zero denominator in Lean rational division. -/
def breadth (a : ℚ) := 1+max a.num.natAbs.log2 a.den.log2

theorem limit_num (a : ℚ) : a.num.natAbs ≤ 2 ^ breadth a := by
  by_cases h : a.num.natAbs=0
  · rw [h];exact Nat.zero_le _
  exact ((Nat.log2_lt h).mp (by unfold breadth;omega)).le
theorem limit_den (a : ℚ) : a.den ≤ 2 ^ breadth a :=
  ((Nat.log2_lt a.den_ne_zero).mp (by unfold breadth;omega)).le

theorem log_le {a b : ℕ} (h : a ≤ 2^b) : a.log2 ≤ b := by
  by_cases ha : a=0
  · simp [ha]
  apply Nat.le_of_lt_succ
  apply (Nat.log2_lt ha).mpr
  rw [pow_succ]
  have := Nat.one_le_pow b 2 (by decide)
  omega

theorem width_le {a : ℚ} {k : ℕ} (hn : a.num.natAbs ≤ 2^k)
    (hd : a.den ≤ 2^k) : breadth a ≤ 1+k :=
  Nat.add_le_add_left (max_le (log_le hn) (log_le hd)) 1

theorem divide_gcd (a : ℤ) (k : ℕ) :
    (a / ((a.natAbs.gcd k : ℕ) : ℤ)).natAbs ≤ a.natAbs := by
  by_cases ha : a.natAbs=0
  · simp [Int.natAbs_eq_zero.mp ha]
  have hg : 0 < a.natAbs.gcd k := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ha)
  have hv : ((a.natAbs.gcd k:ℕ):ℤ) ∣ a := by
    rw [← Int.dvd_natAbs]
    exact Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
  have he := congrArg Int.natAbs (Int.ediv_mul_cancel hv)
  rw [Int.natAbs_mul,Int.natAbs_natCast] at he
  exact (Nat.le_mul_of_pos_right _ hg).trans_eq he

theorem add_width (a b : ℚ) : breadth (a+b) ≤ breadth a+breadth b+2 := by
  let k := breadth a + breadth b
  apply le_trans (b:=1+(k+1)) _ (by unfold k;omega)
  apply width_le
  · rw [Rat.num_add]
    apply (divide_gcd ..).trans
    apply (Int.natAbs_add_le ..).trans
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
      pow_succ,Nat.mul_two]
    unfold k
    rw [pow_add]
    refine Nat.add_le_add (Nat.mul_le_mul (limit_num a) (limit_den b)) ?_
    rw [Nat.mul_comm b.num.natAbs]
    exact Nat.mul_le_mul (limit_den a) (limit_num b)
  rw [Rat.den_add]
  refine (Nat.div_le_self _ _).trans ?_
  exact (Nat.mul_le_mul (limit_den a) (limit_den b)).trans
    ((pow_add ..).symm.le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))

theorem mul_width (a b : ℚ) : breadth (a*b) ≤ breadth a+breadth b+1 := by
  rw [Nat.add_comm _ 1]
  apply width_le
  · rw [Rat.num_mul,pow_add]
    apply (divide_gcd ..).trans
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (limit_num a) (limit_num b)
  rw [Rat.den_mul,pow_add]
  exact (Nat.div_le_self ..).trans (Nat.mul_le_mul (limit_den a) (limit_den b))

theorem neg_width (a : ℚ) : breadth (-a)=breadth a := by simp [breadth]
theorem inv_width (a : ℚ) : breadth a⁻¹ ≤ 1+breadth a := by
  apply width_le
  · rw [Rat.num_inv,Int.natAbs_mul,Int.natAbs_natCast]
    have h : a.num.sign.natAbs ≤ 1 := by
      unfold Int.sign;split <;> decide
    exact (Nat.mul_le_mul_right _ h).trans ((Nat.one_mul _).le.trans (limit_den a))
  rw [Rat.den_inv]
  split
  · exact Nat.one_le_pow _ 2 (by decide)
  exact limit_num _

def digits : Scale → ℚ → ℕ
  | .cells,_ => 0
  | .limbs,a => breadth a

theorem rat_volume (m : Scale) (a : ℚ) : room m a = m.volume a := by
  change m.size [a] = _
  simp

theorem space_lower (m : Scale) (a : ℚ) : digits m a ≤ room m a := by
  rw [rat_volume]
  cases m <;> simp only [Scale.volume,digits,breadth] <;> omega

theorem space_upper (m : Scale) (a : ℚ) : room m a ≤ 4+2*digits m a := by
  rw [rat_volume]
  cases m <;> simp only [Scale.volume,digits,breadth] <;> omega

theorem sum_digits (m : Scale) (a b : ℚ) : digits m (a+b) ≤ digits m a+digits m b+2 := by
  cases m
  · simp [digits]
  exact add_width .. 

theorem prod_digits (m : Scale) (a b : ℚ) : digits m (a*b) ≤ digits m a+digits m b+2 := by
  cases m
  · simp [digits]
  exact (mul_width a b).trans (Nat.le_succ _)

end Tempo
