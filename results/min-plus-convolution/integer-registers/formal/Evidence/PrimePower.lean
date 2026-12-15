import Evidence.PrimeSieve

/-! Short-modulus powering by repeated squaring. The recursion is bounded
by the declared number of exponent bits. Each nontrivial level performs
two products, two reductions, a parity test and a halving. -/
namespace MinPlus.PrimeSetup
open RealT4

def square (n p a : ℕ) : ℕ → ℕ → Run ℕ
  | 0, _ => ⟨1, tick n⟩
  | k+1,e =>
    let v := square n p a k (e/2)
    let z := v.val * v.val
    let u := (z % p) * (if e%2 = 0 then 1 else a)
    ⟨u % p, v.cost + tick (max n (max z u))⟩

theorem square_small {n p a : ℕ} (hp : 1 < p) (k e : ℕ) :
    (square n p a k e).val < p := by
  cases k with
  | zero => exact hp
  | succ k => exact Nat.mod_lt _ (by omega)

theorem square_eq {n p a k e : ℕ} (he : e < 2^k) :
    ((square n p a k e).val : ZMod p) = (a : ZMod p)^e := by
  induction k generalizing e with
  | zero =>
    have h : e = 0 := by rw [pow_zero] at he; omega
    simp [h,square]
  | succ k ih =>
    rw [pow_succ] at he
    have hd : e/2 < 2^k := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr he
    have bit : ((↑(if e%2 = 0 then 1 else a) : ZMod p)) = (a : ZMod p)^(e%2) := by
      split
      · rename_i h; simp [h]
      · rw [show e%2=1 by omega,pow_one]
    simp only [square,ZMod.natCast_mod,Nat.cast_mul,ih hd,bit,← pow_add]
    congr 1
    omega

theorem square_cost {n p a : ℕ} (hp : 1 < p) (hn : p ≤ n) (ha : a < p) (k e : ℕ) :
    (square n p a k e).cost ≤ (k+1)*tick (n*n) := by
  have hl : n ≤ n*n := Nat.le_mul_of_pos_left n (by omega)
  induction k generalizing e with
  | zero =>
    simp only [square,zero_add,one_mul]
    exact tick_mono hl
  | succ k ih =>
    let x := (square n p a k (e/2)).val
    have hx : x ≤ n := (square_small hp _ _).le.trans hn
    have hy : x*x % p ≤ n := (Nat.mod_lt _ (by omega : 0 < p)).le.trans hn
    have hz : (if e%2 = 0 then 1 else a) ≤ n := by split <;> omega
    simp only [square]
    rw [Nat.succ_mul (k+1)]
    exact Nat.add_le_add (ih _) (tick_mono (max_le hl
      (max_le (Nat.mul_le_mul hx hx) (Nat.mul_le_mul hy hz))))

def power (n p a e : ℕ) : Run ℕ := square n p a (bits p) e

theorem power_one {n p a e : ℕ} (hp : 1 < p) (he : e ≤ p) :
    (power n p a e).val = 1 ↔ (a : ZMod p)^e = 1 := by
  have h : ((power n p a e).val : ZMod p) = (a : ZMod p)^e :=
    square_eq (he.trans_lt (fits_bits p))
  constructor
  · intro u
    rw [← h,u,Nat.cast_one]
  · intro u
    rw [u] at h
    have h' := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (show (power n p a e).val < p from square_small hp _ _),
        ZMod.val_one'' (by omega)] at h'
    exact h'

theorem power_cost {n p a : ℕ} (hp : 1 < p) (hn : p ≤ n) (ha : a < p) (e : ℕ) :
    (power n p a e).cost ≤ (bits p+1)*tick (n*n) :=
  square_cost hp hn ha _ _

end MinPlus.PrimeSetup
