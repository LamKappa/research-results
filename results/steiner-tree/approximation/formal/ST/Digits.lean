import ST.Kernel
import KSum.Network

/-! Radix packing only speeds up kernel evaluation. The proofs establish
ordinary pointwise inequalities, with no carries between lanes. -/
namespace ST.Kernel

def digit (z i : ℕ) := z / radix ^ i % radix

theorem digit_zero (z) : digit z 0 = z % radix := by simp [digit]

theorem digit_succ (z i) : digit z (i+1) = digit (z/radix) i := by
  simp only [digit, Nat.div_div_eq_div_mul, pow_succ']

theorem digit0 (i) : digit 0 i = 0 := by simp [digit]

theorem digit_add {x y i : ℕ}
    (h : ∀ j ≤ i, digit x j + digit y j < radix) :
    digit (x+y) i = digit x i + digit y i := by
  induction i generalizing x y with
  | zero =>
    have e := h 0 le_rfl
    simp only [digit_zero] at e ⊢
    rw [Nat.add_mod,Nat.mod_eq_of_lt e]
  | succ i ih =>
    have e := h 0 (Nat.zero_le _)
    rw [digit_zero,digit_zero] at e
    have eq : (x+y)/radix = x/radix + y/radix := by
      have hh : x+y=radix*(x/radix + y/radix)+(x%radix+y%radix) := by
        rw [mul_add,add_add_add_comm,Nat.div_add_mod,Nat.div_add_mod]
      rw [hh,Nat.mul_add_div (by decide : 0 < radix),Nat.div_eq_of_lt e,add_zero]
    rw [digit_succ,eq,digit_succ,digit_succ]
    exact ih fun j hj => by
      rw [← digit_succ,← digit_succ]
      exact h _ (Nat.succ_le_succ hj)

theorem digit_mul {x w i : ℕ}
    (h : ∀ j ≤ i, digit x j * w < radix) :
    digit (x*w) i = digit x i * w := by
  have hh (a : ℕ) : a*w = radix*(a/radix*w)+a%radix*w := by
    rw [←mul_assoc, ←add_mul, Nat.div_add_mod]
  induction i generalizing x with
  | zero =>
    have e := h 0 le_rfl
    rw [digit_zero] at e
    rw [digit_zero,hh x,Nat.mul_add_mod,Nat.mod_eq_of_lt e,digit_zero]
  | succ i ih =>
    have e := h 0 (Nat.zero_le _)
    rw [digit_zero] at e
    have eq : (x*w)/radix = x/radix*w := by
      rw [hh x,Nat.mul_add_div (by decide : 0 < radix),Nat.div_eq_of_lt e,add_zero]
    rw [digit_succ,eq,digit_succ]
    exact ih fun j hj => by
      rw [← digit_succ]
      exact h _ (Nat.succ_le_succ hj)

theorem detected (z mask i : ℕ) (mark : mask.testBit (91 + 92*i))
    (pass : z &&& mask = mask) : high ≤ digit z i := by
  have e : z.testBit (91+92*i) := by
    have t : (z &&& mask).testBit (91+92*i) := by rw [pass]; exact mark
    simpa only [Nat.testBit_and,mark,Bool.and_true] using t
  have d : (digit z i).testBit 91 := by
    rw [digit,show radix = 2^92 by decide, ← pow_mul,Nat.testBit_mod_two_pow,←Nat.testBit_add]
    simpa using e
  by_contra! h
  have f : (digit z i).testBit 91 = false := Nat.testBit_lt_two_pow h
  exact Bool.noConfusion (d.symm.trans f)

def sumInput (x : ℕ → ℝ) := ∑ i ∈ Finset.range 48, x i
def amount (x : ℕ → ℝ) (r : ℕ) := ∑ i ∈ Finset.range 48, (digit r (i+1) : ℝ)*x i

structure Bound (x : ℕ → ℝ) (n r : ℕ) : Prop where
  tag : digit r 0 = n
  le : ∀ j ≤ 48, digit r j ≤ n*(2*bias)
  pay : amount x r ≤ (n:ℝ)*bias*sumInput x

theorem safe {n : ℕ} (h : n ≤ 18*width) : n*(2*bias) < radix :=
  lt_of_le_of_lt (Nat.mul_le_mul_right _ h) (by decide)

theorem nil_bound (x : ℕ → ℝ) : Bound x 0 0 := by
  constructor
  · exact digit0 0
  · simp [digit0]
  · simp [amount,digit0]

theorem Bound.mul {x : ℕ → ℝ} {w r : ℕ} (a : Bound x 1 r)
    (h : w ≤ width) : Bound x w (r*w) := by
  have cap (j : ℕ) (hj : j ≤ 48) : digit r j * w ≤ w*(2*bias) := by
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ ((a.le _ hj).trans (by rw [one_mul]))
  have same (i : ℕ) (hi : i ≤ 48) : digit (r*w) i = digit r i * w :=
    digit_mul fun j hj => (cap j (hj.trans hi)).trans_lt (safe (by omega))
  constructor
  · rw [same 0 (by decide),a.tag,one_mul]
  · exact fun i hi => (same _ hi).trans_le (cap _ hi)
  · have eq : amount x (r*w) = w * amount x r := by
      rw [amount,amount,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [same _ (Finset.mem_range.mp hi),Nat.cast_mul]; ring
    rw [eq]
    have h1 := mul_le_mul_of_nonneg_left a.pay (Nat.cast_nonneg (α := ℝ) w)
    simpa only [Nat.cast_one,one_mul, mul_assoc] using h1

theorem Bound.add {x : ℕ → ℝ} {a b u v : ℕ} (h : Bound x a u) (k : Bound x b v)
    (cap : a+b ≤ 18*width) : Bound x (a+b) (u+v) := by
  have le (i) (hi : i ≤ 48) : digit u i + digit v i ≤ (a+b)*(2*bias) := by
    rw [add_mul]; exact add_le_add (h.le _ hi) (k.le _ hi)
  have same (i : ℕ) (hi : i ≤ 48) : digit (u+v) i = digit u i + digit v i :=
    digit_add fun j hj => (le j (hj.trans hi)).trans_lt (safe cap)
  constructor
  · rw [same 0 (by decide),h.tag,k.tag]
  · exact fun i hi => (same _ hi).trans_le (le _ hi)
  · have eq : amount x (u+v) = amount x u + amount x v := by
      rw [amount,amount,amount,←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => by
        rw [same _ (Finset.mem_range.mp hi),Nat.cast_add,add_mul]
    rw [eq,Nat.cast_add,add_mul,add_mul]
    exact add_le_add h.pay k.pay
end ST.Kernel
