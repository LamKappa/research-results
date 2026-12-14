import KSum

/-!
# Binary arithmetic with measured scans

The external operations derive their working widths from binary lengths.
Each result is paired with a cost annotation. The annotation is accumulated
by the executed branches and recursive calls. Arithmetic on cost annotations
does not belong to the computation that they measure.

The scan model permits copying, sign, zero and order tests, signed or
unsigned addition and subtraction, a one-position shift, low-bit extraction,
and reading binary lengths. A scan of a padded word pays for four passes
of its full width. The algorithms implement products, quotient and remainder,
Euclid's algorithm and normalized fractions on top of these scans.
-/

namespace KSum.WordOps

open Bits (bitLength lt_pow_bitLength)

namespace Binary

def width (n : ℕ) := 2*n + 2

def scan (n : ℕ) := 4 * width n

def high (a : ℕ) := a >>> 1

def low (a : ℕ) := a &&& 1

theorem split_bits (a : ℕ) : high a + high a + low a = a := by
  simp only [high, low, Nat.shiftRight_eq_div_pow, pow_one, Nat.and_one_is_mod]
  omega

theorem low_cases (a : ℕ) : low a = 0 ∨ low a = 1 := by
  rw [low, Nat.and_one_is_mod]
  exact Nat.mod_two_eq_zero_or_one a

theorem high_lt {k a : ℕ} (ha : a < 2 ^ (k+1)) : high a < 2 ^ k := by
  rw [pow_succ] at ha
  have hb := split_bits a
  omega

/-- Shift the quotient and remainder; at most one subtraction is needed.
    Doubling uses one addition. -/
def push (b bit : ℕ) (qr : ℕ × ℕ) : ℕ × ℕ :=
  let q := qr.1 + qr.1
  let r := qr.2 + qr.2 + bit
  if r < b then (q, r) else (q + 1, r - b)

/- Each primitive in this section acts on one or two padded magnitudes.
Outputs include a sign or comparison bit where appropriate. A conditional
copy reads both inputs. The two safe candidate values in a digit update
are evaluated before the copy, so the schedule is independent of the bit. -/
namespace Prim

def copy (n a : ℕ) : ℕ × ℕ := (a,scan n)
def add (n a b : ℕ) : ℕ × ℕ := (a+b,scan n)
def sub (n a b : ℕ) : ℕ × ℕ := (a-b,scan n)
def smaller (n a b : ℕ) : Bool × ℕ := (decide (a < b),scan n)
def zero (n a : ℕ) : Bool × ℕ := (decide (a = 0),scan n)
def pick (n : ℕ) (p : Bool) (a b : ℕ) : ℕ × ℕ := (if p then a else b,scan n)
def hi (n a : ℕ) : ℕ × ℕ := (high a,scan n)
def lo (n a : ℕ) : ℕ × ℕ := (low a,scan n)

end Prim

/-- The remainder test controls both output digits. The shifted quotient,
its successor, the shifted remainder and the truncated difference are all
computed explicitly. -/
def pushRun (n b bit : ℕ) (qr : ℕ × ℕ) : (ℕ × ℕ) × ℕ :=
  let q := Prim.add n qr.1 qr.1
  let r := Prim.add n qr.2 qr.2
  let s := Prim.add n r.1 bit
  let h := Prim.smaller n s.1 b
  let q' := Prim.add n q.1 1
  let s' := Prim.sub n s.1 b
  let u := Prim.pick n h.1 q.1 q'.1
  let v := Prim.pick n h.1 s.1 s'.1
  ((u.1,v.1), q.2 + r.2 + s.2 + h.2 + q'.2 + s'.2 + u.2 + v.2)

theorem pushRun_eq (n b bit : ℕ) (qr : ℕ × ℕ) :
    pushRun n b bit qr = (push b bit qr, 8 * scan n) := by
  simp only [pushRun, Prim.add, Prim.sub, Prim.smaller, Prim.pick, push]
  apply Prod.ext
  · by_cases h : qr.2 + qr.2 + bit < b <;> simp [h]
  · dsimp only
    ring

/-- Structural recursion costs one counter test at exit and one test and
one decrement per positive digit. The split uses two one-word scans. -/
def divLoop (n b : ℕ) : ℕ → ℕ → (ℕ × ℕ) × ℕ
  | 0, _ =>
    let q := Prim.copy n 0
    let r := Prim.copy n 0
    ((q.1,r.1),scan n + q.2 + r.2)
  | k+1, a =>
    let h := Prim.hi n a
    let l := Prim.lo n a
    let z := divLoop n b k h.1
    let p := pushRun n b l.1 z.1
    (p.1, z.2 + h.2 + l.2 + p.2 + 2 * scan n)

/-- The zero divisor case agrees with the natural-number conventions
    for both quotient and remainder. -/
def divMod (n a b : ℕ) : (ℕ × ℕ) × ℕ :=
  if b = 0 then ((0, a), 3 * scan n) else
    let z := divLoop n b n a
    (z.1, z.2 + 2 * scan n)

private theorem unique_pair {a b q r : ℕ} (hb : 0 < b) (he : r + b * q = a)
    (hr : r < b) : (q, r) = (a / b, a % b) := by
  obtain ⟨hq, hr⟩ := (Nat.div_mod_unique hb).mpr ⟨he, hr⟩
  rw [hq, hr]

theorem push_fst (a : ℕ) {b : ℕ} (hb : 0 < b) :
    push b (low a) (high a / b, high a % b) = (a / b, a % b) := by
  have hs := split_bits a
  have hl := low_cases a
  have hr := Nat.mod_lt (high a) hb
  have hd := Nat.mod_add_div (high a) b
  simp only [push]
  split
  · refine unique_pair hb ?_ (by assumption)
    rw [Nat.mul_add]
    omega
  · refine unique_pair hb ?_ (by omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
    omega

theorem divLoop_fst (n : ℕ) {b k a : ℕ} (hb : 0 < b) (ha : a < 2 ^ k) :
    (divLoop n b k a).1 = (a / b, a % b) := by
  induction k generalizing a with
  | zero =>
    have h : a = 0 := by simpa using ha
    simp [divLoop, Prim.copy, h]
  | succ k ih =>
    simp only [divLoop, Prim.hi, Prim.lo, pushRun_eq, ih (high_lt ha)]
    exact push_fst a hb

theorem divMod_value {n a : ℕ} (ha : a < 2 ^ n) (b : ℕ) :
    (divMod n a b).1 = (a / b, a % b) := by
  by_cases hb : b = 0
  · simp [divMod, hb]
  · simp only [divMod, ite_eq_right hb]
    exact divLoop_fst n (Nat.pos_of_ne_zero hb) ha

theorem divMod_spec {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    (divMod n a b).1 = (a / b, a % b) ∧ (divMod n a b).1.1 < 2 ^ n ∧
      (divMod n a b).1.2 < 2 ^ n ∧ (b ≠ 0 → (divMod n a b).1.2 < b) := by
  rw [divMod_value ha]
  exact ⟨rfl, (Nat.div_le_self _ _).trans_lt ha,
    if h : b = 0 then (Nat.mod_le _ _).trans_lt ha else
      (Nat.mod_lt _ (Nat.pos_of_ne_zero h)).trans hb,
    fun h => Nat.mod_lt _ (Nat.pos_of_ne_zero h)⟩

theorem divMod_fst {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    (divMod n a b).1 = (a / b, a % b) := (divMod_spec ha hb).1

theorem divLoop_cost (n b k a : ℕ) : (divLoop n b k a).2 = (3 + k * 12) * scan n := by
  induction k generalizing a with
  | zero => simp only [divLoop,Prim.copy]; ring
  | succ k ih => simp only [divLoop, Prim.hi, Prim.lo, pushRun_eq, ih]; ring

theorem divMod_bound (n a b : ℕ) : (divMod n a b).2 ≤ 128 * (n+1)^2 := by
  simp only [divMod, divLoop_cost, scan, width]
  split <;> linarith only [Nat.zero_le n, Nat.zero_le (n^2)]

/-- Each digit takes a high and low scan, copies the fixed multiplicand,
doubles the partial product, adds the multiplicand, and selects the correct
result. The final copy returns this word to the previous frame. -/
def mulLoop (n b : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 2 * scan n)
  | k+1, a =>
    let h := Prim.hi n a
    let l := Prim.lo n a
    let y := Prim.copy n b
    let z := mulLoop n y.1 k h.1
    let u := Prim.add n z.1 z.1
    let v := Prim.add n u.1 b
    let e := Prim.zero n l.1
    let r := Prim.pick n e.1 u.1 v.1
    let p := Prim.copy n r.1
    (p.1, z.2 + h.2 + l.2 + y.2 + u.2 + v.2 + e.2 + r.2 + p.2 + 2 * scan n)

def mul (n a b : ℕ) : ℕ × ℕ := mulLoop n b n a

theorem mulLoop_fst (n b : ℕ) {k a : ℕ} (ha : a < 2 ^ k) :
    (mulLoop n b k a).1 = a * b := by
  induction k generalizing a with
  | zero =>
    have h : a = 0 := by simpa using ha
    simp [mulLoop, h]
  | succ k ih =>
    have he : a * b = high a * b + high a * b + low a * b := by
      rw [← Nat.add_mul, ← Nat.add_mul, split_bits]
    simp only [mulLoop, Prim.hi, Prim.lo, Prim.copy, Prim.add, Prim.zero, Prim.pick, ih (high_lt ha)]
    rw [he]
    rcases low_cases a with h | h <;> simp [h]

theorem product_size {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    a * b < 2 ^ (2 * n) := by
  rw [two_mul, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le ha hb.le (by positivity)

theorem mul_spec {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    (mul n a b).1 = a * b ∧ (mul n a b).1 < 2 ^ (2 * n) := by
  rw [mul, mulLoop_fst n b ha]
  exact ⟨rfl, product_size ha hb⟩

theorem mul_fst {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    (mul n a b).1 = a * b := (mul_spec ha hb).1

theorem mulLoop_cost (n b k a : ℕ) : (mulLoop n b k a).2 = (2 + k * 10) * scan n := by
  induction k generalizing a with
  | zero => simp [mulLoop]
  | succ k ih => simp only [mulLoop, Prim.hi, Prim.lo, Prim.copy, Prim.add, Prim.zero, Prim.pick, ih]; ring

theorem mul_bound (n a b : ℕ) : (mul n a b).2 ≤ 128 * (n+1)^2 := by
  rw [mul, mulLoop_cost, scan, width]
  linarith only [Nat.zero_le n, Nat.zero_le (n^2)]

/-- A pair of Euclidean steps strictly halves the first operand whenever
    both divisions are needed. -/
theorem half_remainder {a r : ℕ} (hr : 0 < r) (hlt : r < a) :
    a % r + a % r < a := by
  by_cases h : r + r ≤ a
  · have hm := Nat.mod_lt a hr
    omega
  · rw [Nat.mod_eq_sub_mod hlt.le]
    have hm := Nat.mod_le (a-r) r
    omega

private theorem next_lt {k a r : ℕ} (ha : a < 2 ^ (k+1)) (hr : 0 < r) (hlt : r < a) :
    a % r < 2 ^ k := by
  have hs := half_remainder hr hlt
  rw [pow_succ] at ha
  omega

/-- One unit of fuel permits two divisions. A second zero test may
end the run immediately. The retained operand and remainder are copied
before the calls which would otherwise overwrite them. -/
def gcdLoop (n : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, b =>
    let r := Prim.copy n b
    (r.1, scan n + r.2)
  | k+1, a, b =>
    let h := Prim.zero n a
    if h.1 then
      let r := Prim.copy n b
      (r.1, scan n + h.2 + r.2)
    else
      let c := Prim.copy n a
      let x := divMod n b a
      let e := Prim.zero n x.1.2
      if e.1 then
        let r := Prim.copy n c.1
        (r.1, x.2 + scan n + h.2 + c.2 + e.2 + r.2)
      else
        let d := Prim.copy n x.1.2
        let y := divMod n c.1 x.1.2
        let t := Prim.copy n y.1.2
        let z := gcdLoop n k t.1 d.1
        let r := Prim.copy n z.1
        (r.1, x.2 + y.2 + z.2 + h.2 + c.2 + e.2 + d.2 + t.2 + r.2 + 2 * scan n)

private theorem gcdLoop_step (n k a b : ℕ) :
    gcdLoop n (k+1) a b =
      if a = 0 then (b, 3 * scan n) else
        let x := divMod n b a
        if x.1.2 = 0 then (a, x.2 + 5 * scan n) else
          let y := divMod n a x.1.2
          let z := gcdLoop n k y.1.2 x.1.2
          (z.1, x.2 + y.2 + z.2 + 8 * scan n) := by
  rw [gcdLoop]
  dsimp only [Prim.copy, Prim.zero]
  by_cases ha : a = 0
  · simp [ha]
    ring
  · by_cases hr : (divMod n b a).1.2 = 0
    · simp [ha,hr]
      ring
    · simp [ha,hr]
      ring

def gcd (n a b : ℕ) : ℕ × ℕ := gcdLoop n n a b

theorem gcdLoop_fst {n k a b : ℕ} (hk : k ≤ n) (ha : a < 2 ^ k) (hb : b < 2 ^ n) :
    (gcdLoop n k a b).1 = Nat.gcd a b := by
  induction k generalizing a b with
  | zero =>
    have hz : a = 0 := by simpa using ha
    simp [gcdLoop, Prim.copy, hz]
  | succ k ih =>
    have ha' := ha.trans_le (Nat.pow_le_pow_right (by decide) hk)
    by_cases h0 : a = 0
    · simp [gcdLoop_step, h0]
    have hr : b % a < a := Nat.mod_lt b (Nat.pos_of_ne_zero h0)
    simp only [gcdLoop_step, ite_eq_right h0, divMod_value hb, divMod_value ha']
    rw [Nat.gcd_rec a b]
    split
    · rename_i hz
      rw [hz, Nat.gcd_zero_left]
    · rename_i hz
      rw [Nat.gcd_rec (b % a) a]
      exact ih (Nat.le_of_succ_le hk) (next_lt ha (Nat.pos_of_ne_zero hz) hr)
        (hr.trans ha')

theorem gcd_fst {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    (gcd n a b).1 = Nat.gcd a b := gcdLoop_fst le_rfl ha hb

theorem gcd_spec {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    (gcd n a b).1 = Nat.gcd a b ∧ (gcd n a b).1 < 2 ^ n := by
  rw [gcd_fst ha hb]
  refine ⟨rfl, ?_⟩
  by_cases hz : a = 0
  · rwa [hz, Nat.gcd_zero_left]
  · exact (Nat.gcd_le_left b (Nat.pos_of_ne_zero hz)).trans_lt ha

theorem gcdLoop_bound (n k a b : ℕ) :
    (gcdLoop n k a b).2 ≤ (k+1) * (512 * (n+1)^2) := by
  have hs : 8 * scan n ≤ 64 * (n+1)^2 := by
    unfold scan width
    linarith only [Nat.zero_le n, Nat.zero_le (n^2)]
  induction k generalizing a b with
  | zero =>
    simp only [gcdLoop, Prim.copy, Nat.zero_add, Nat.one_mul]
    omega
  | succ k ih =>
    have h1 := divMod_bound n b a
    have h2 := divMod_bound n a (divMod n b a).1.2
    have hrec := ih (divMod n a (divMod n b a).1.2).1.2 (divMod n b a).1.2
    rw [gcdLoop_step, Nat.succ_mul (k+1) (512*(n+1)^2)]
    dsimp only
    split
    · omega
    · split <;> omega

theorem gcd_bound (n a b : ℕ) : (gcd n a b).2 ≤ 512 * (n+1)^3 := by
  apply le_trans (gcdLoop_bound n n a b)
  rw [pow_succ _ 2]
  apply le_of_eq
  ac_rfl

/-- Data words exclude the cost counter, which is a proof annotation. -/
def Fits (n x : ℕ) : Prop := x < 2 ^ width n

theorem fits_input {n x : ℕ} (hx : x < 2 ^ n) : Fits n x :=
  hx.trans_le (Nat.pow_le_pow_right (by decide) (by unfold width; omega))

theorem fits_mono {n x y : ℕ} (h : Fits n y) (hle : x ≤ y) : Fits n x := hle.trans_lt h

/-- All operands and both intermediate sums in a doubling step. -/
def PairFits (n x y : ℕ) : Prop :=
  Fits n x ∧ Fits n y ∧ Fits n (x+x) ∧ Fits n (x+x+y)

private theorem pair_fits {n x y : ℕ} (hx : x < 2 ^ (2*n)) (hy : y ≤ 2 ^ (2*n)) :
    PairFits n x y := by
  have hs : Fits n (x+x+y) := by
    rw [Fits, width, pow_add]
    norm_num
    omega
  exact ⟨fits_mono hs (by omega), fits_mono hs (by omega), fits_mono hs (by omega), hs⟩

private theorem double_width {n x : ℕ} (hx : x < 2 ^ n) : x < 2 ^ (2*n) :=
  hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

/-- Safety follows the actual sequence of returned partial quotients
    and remainders. Both branches of push are covered. -/
def DivSafe (n b : ℕ) : ℕ → ℕ → Prop
  | 0, a => Fits n a ∧ Fits n b ∧ Fits n 0
  | k+1, a =>
    let qr := (divLoop n b k (high a)).1
    Fits n (k+1) ∧ Fits n a ∧ Fits n b ∧
    PairFits n qr.1 1 ∧ PairFits n qr.2 (low a) ∧
    Fits n (qr.2 + qr.2 + low a - b) ∧ DivSafe n b k (high a)

theorem divLoop_safe {n k a b : ℕ} (hk : k ≤ n) (ha : a < 2 ^ k)
    (hb : b < 2 ^ n) (hb0 : 0 < b) : DivSafe n b k a := by
  induction k generalizing a with
  | zero =>
    exact ⟨fits_input (ha.trans_le (Nat.pow_le_pow_right (by decide) hk)),
      fits_input hb, fits_input (by positivity)⟩
  | succ k ih =>
    have hA := ha.trans_le (Nat.pow_le_pow_right (by decide) hk)
    have hK := Nat.le_of_succ_le hk
    have hX := (high_lt ha).trans_le (Nat.pow_le_pow_right (by decide) hK)
    have hq := (Nat.div_le_self (high a) b).trans_lt (double_width hX)
    have hr := (Nat.mod_le (high a) b).trans_lt (double_width hX)
    have hlo : low a ≤ 2 ^ (2*n) := by
      have h := Nat.one_le_two_pow (n := 2*n)
      rcases low_cases a with hbit | hbit <;> omega
    have hs := pair_fits hr hlo
    simp only [DivSafe, divLoop_fst n hb0 (high_lt ha)]
    exact ⟨fits_input (hk.trans_lt Nat.lt_two_pow_self), fits_input hA, fits_input hb,
      pair_fits hq Nat.one_le_two_pow, hs, fits_mono hs.2.2.2 (Nat.sub_le _ _),
      ih hK (high_lt ha)⟩

theorem divMod_safe {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    Fits n a ∧ Fits n b ∧ Fits n (divMod n a b).1.1 ∧ Fits n (divMod n a b).1.2 ∧
      (b ≠ 0 → DivSafe n b n a) := by
  obtain ⟨_, hq, hr, _⟩ := divMod_spec ha hb
  exact ⟨fits_input ha, fits_input hb, fits_input hq, fits_input hr,
    fun h => divLoop_safe le_rfl ha hb (Nat.pos_of_ne_zero h)⟩

def MulSafe (n b : ℕ) : ℕ → ℕ → Prop
  | 0, a => Fits n a ∧ Fits n b ∧ Fits n 0
  | k+1, a =>
    let q := (mulLoop n b k (high a)).1
    Fits n (k+1) ∧ Fits n a ∧ Fits n (low a) ∧ PairFits n q b ∧ MulSafe n b k (high a)

theorem mulLoop_safe {n k a b : ℕ} (hk : k ≤ n) (ha : a < 2 ^ k) (hb : b < 2 ^ n) :
    MulSafe n b k a := by
  induction k generalizing a with
  | zero =>
    exact ⟨fits_input (ha.trans_le (Nat.pow_le_pow_right (by decide) hk)),
      fits_input hb, fits_input (by positivity)⟩
  | succ k ih =>
    have hA := ha.trans_le (Nat.pow_le_pow_right (by decide) hk)
    have hK := Nat.le_of_succ_le hk
    have hX := (high_lt ha).trans_le (Nat.pow_le_pow_right (by decide) hK)
    have hlow : low a ≤ a := by have := split_bits a; omega
    simp only [MulSafe, mulLoop_fst n b (high_lt ha)]
    exact ⟨fits_input (hk.trans_lt Nat.lt_two_pow_self), fits_input hA,
      fits_mono (fits_input hA) hlow, pair_fits (product_size hX hb) (double_width hb).le,
      ih hK (high_lt ha)⟩

theorem mul_safe {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    MulSafe n b n a ∧ Fits n (mul n a b).1 :=
  ⟨mulLoop_safe le_rfl ha hb, (mul_spec ha hb).2.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right (2*n) 2))⟩

def GcdSafe (n : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0, a, b => Fits n a ∧ Fits n b
  | k+1, a, b =>
    Fits n (k+1) ∧ Fits n a ∧ Fits n b ∧
    (a ≠ 0 →
      let r := (divMod n b a).1.2
      DivSafe n a n b ∧ Fits n r ∧
      (r ≠ 0 →
        let s := (divMod n a r).1.2
        DivSafe n r n a ∧ Fits n s ∧ GcdSafe n k s r))

theorem gcdLoop_safe {n k a b : ℕ} (hk : k ≤ n) (ha : a < 2 ^ k) (hb : b < 2 ^ n) :
    GcdSafe n k a b := by
  induction k generalizing a b with
  | zero =>
    exact ⟨fits_input (ha.trans_le (Nat.pow_le_pow_right (by decide) hk)), fits_input hb⟩
  | succ k ih =>
    have hA := ha.trans_le (Nat.pow_le_pow_right (by decide) hk)
    simp only [GcdSafe, divMod_value hb, divMod_value hA]
    refine ⟨fits_input (hk.trans_lt Nat.lt_two_pow_self), fits_input hA, fits_input hb, ?_⟩
    intro h0
    have hr := Nat.mod_lt b (Nat.pos_of_ne_zero h0)
    have hr' := hr.trans hA
    refine ⟨divLoop_safe le_rfl hb hA (Nat.pos_of_ne_zero h0), fits_input hr', ?_⟩
    intro hz
    have hs := next_lt ha (Nat.pos_of_ne_zero hz) hr
    exact ⟨divLoop_safe le_rfl hA hr' (Nat.pos_of_ne_zero hz),
      fits_input ((Nat.mod_le _ _).trans_lt hA), ih (Nat.le_of_succ_le hk) hs hr'⟩

theorem gcd_safe {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    GcdSafe n n a b ∧ Fits n (gcd n a b).1 :=
  ⟨gcdLoop_safe le_rfl ha hb, fits_input (gcd_spec ha hb).2⟩

end Binary

private theorem bitLength_le {n b : ℕ} (hb : 0 < b) (h : n < 2 ^ b) : bitLength n ≤ b := by
  by_cases hn : n = 0
  · subst n
    simpa [bitLength] using (show 1 ≤ b from hb)
  exact (Nat.log2_lt hn).mpr h

theorem bitLength_mono : Monotone bitLength := by
  intro n m h
  exact bitLength_le (Nat.succ_pos _) (h.trans_lt (lt_pow_bitLength m))

theorem bitLength_mul_le (m n : ℕ) : bitLength (m * n) ≤ bitLength m + bitLength n := by
  apply bitLength_le (by unfold bitLength; omega)
  rw [pow_add]
  exact (Nat.mul_le_mul_left m (lt_pow_bitLength n).le).trans_lt
    (Nat.mul_lt_mul_of_pos_right (lt_pow_bitLength m) (by positivity))

def Within (q : ℚ) (B : ℕ) : Prop :=
  bitLength q.num.natAbs ≤ B ∧ bitLength q.den ≤ B

namespace Widths

section Scalar
variable {x y z : ℚ} {b : ℕ}

private theorem within_mono {c : ℕ} (hx : Within x b) (h : b ≤ c) : Within x c :=
  ⟨hx.1.trans h, hx.2.trans h⟩

private theorem product {n m : ℕ} (hn : bitLength n ≤ b) (hm : bitLength m ≤ b) :
    bitLength (n*m) ≤ 2*b := by
  rw [two_mul]
  exact (bitLength_mul_le _ _).trans (Nat.add_le_add hn hm)

private theorem plus_bit {n m : ℕ} (hn : bitLength n ≤ b) (hm : bitLength m ≤ b) :
    bitLength (n+m) ≤ b+1 := by
  have h := (lt_pow_bitLength n).trans_le (Nat.pow_le_pow_right (by decide) hn)
  have h' := (lt_pow_bitLength m).trans_le (Nat.pow_le_pow_right (by decide) hm)
  exact bitLength_le (by omega) (by rw [pow_succ]; omega)

theorem comparison (hx : Within x b) (hy : Within y b) :
    bitLength (x.num * (y.den : ℤ)).natAbs ≤ 2*b ∧
      bitLength (y.num * (x.den : ℤ)).natAbs ≤ 2*b := by
  simp only [Int.natAbs_mul, Int.natAbs_natCast]
  exact ⟨product hx.1 hy.2, product hy.1 hx.2⟩

theorem cross_products (hx : Within x b) (hy : Within y b) :
    let l := x.num * (y.den : ℤ)
    let r := y.num * (x.den : ℤ)
    bitLength (l+r).natAbs ≤ 2*b+1 ∧ bitLength (l-r).natAbs ≤ 2*b+1 ∧
      bitLength (x.num*y.num).natAbs ≤ 2*b ∧ bitLength (x.den*y.den) ≤ 2*b ∧
      bitLength ((x.den : ℤ)*y.num).natAbs ≤ 2*b := by
  obtain ⟨hl,hr⟩ := comparison hx hy
  have h := plus_bit hl hr
  refine ⟨(bitLength_mono (Int.natAbs_add_le _ _)).trans h,
    (bitLength_mono (Int.natAbs_sub_le _ _)).trans h, ?_, product hx.2 hy.2, ?_⟩
  · rw [Int.natAbs_mul]
    exact product hx.1 hy.1
  · rw [mul_comm]
    exact hr

theorem scalar_add (hx : Within x b) (hy : Within y b) : Within (x+y) (2*b+1) := by
  obtain ⟨ha,_,_,hd,_⟩ := cross_products hx hy
  unfold Within
  rw [Rat.num_add, Rat.den_add]
  exact ⟨(bitLength_mono (Int.natAbs_ediv_le_natAbs _ _)).trans ha,
    (bitLength_mono (Nat.div_le_self _ _)).trans (Nat.le_succ_of_le hd)⟩

theorem scalar_neg (hx : Within x b) : Within (-x) b := by
  simpa only [Within, Rat.neg_num, Rat.neg_den, Int.natAbs_neg] using hx

theorem scalar_inv (hx : Within x b) : Within x⁻¹ b := by
  unfold Within
  rw [Rat.num_inv, Rat.den_inv, Int.natAbs_mul, Int.natAbs_sign, Int.natAbs_natCast]
  have h₁ := (bitLength_mono (show 1 ≤ x.den from x.den_pos)).trans hx.2
  have h₀ := (bitLength_mono (Nat.zero_le 1)).trans h₁
  split
  · exact ⟨by rw [zero_mul]; exact h₀,h₁⟩
  · exact ⟨by rw [one_mul]; exact hx.2,hx.1⟩

theorem scalar_mul (hx : Within x b) (hy : Within y b) : Within (x*y) (2*b) := by
  obtain ⟨_,_,ha,hd,_⟩ := cross_products hx hy
  unfold Within
  rw [Rat.num_mul, Rat.den_mul]
  exact ⟨(bitLength_mono (Int.natAbs_ediv_le_natAbs _ _)).trans ha,
    (bitLength_mono (Nat.div_le_self _ _)).trans hd⟩

def Arithmetic (x y z : ℚ) := z = x+y ∨ z = x-y ∨ z = x*y ∨ z = x/y

theorem scalar (hx : Within x b) (hy : Within y b) (hz : Arithmetic x y z) :
    Within z (2*b+1) := by
  rcases hz with rfl | rfl | rfl | rfl
  · exact scalar_add hx hy
  · rw [sub_eq_add_neg]
    exact scalar_add hx (scalar_neg hy)
  · exact within_mono (scalar_mul hx hy) (Nat.le_succ _)
  · rw [div_eq_mul_inv]
    exact within_mono (scalar_mul hx (scalar_inv hy)) (Nat.le_succ _)

end Scalar

end Widths

namespace RatCost

/- The eight scans of a signed linear step cover loading two signs and
magnitudes, selecting an orientation, comparison, one carry or borrow
pass and writing the result. A rational result is assembled from the
computed fields with erased proofs. -/

def work (n : ℕ) := 2*n + 1
def linear (n : ℕ) := 8 * Binary.scan n
def cap (n : ℕ) := 8192 * (n+1)^3

theorem linear_cost (n : ℕ) : linear n = 64 * (n+1) := by
  unfold linear Binary.scan Binary.width
  ring

private theorem small {n a : ℕ} (h : bitLength a ≤ n) : a < 2^n :=
  (lt_pow_bitLength a).trans_le (Nat.pow_le_pow_right (by decide) h)

private theorem den_small {n : ℕ} {x : ℚ} (hx : Within x n) :
    bitLength (x.den : ℤ).natAbs ≤ n := by
  rw [Int.natAbs_natCast]
  exact hx.2

/-- Restore the sign of a magnitude by a branch and possible negation. -/
def signed (s a : ℤ) : ℤ := if s < 0 then -a else if s = 0 then 0 else a

theorem signed_eq (s a : ℤ) : signed s a = s.sign * a := by
  rcases lt_trichotomy s 0 with h | rfl | h
  · simp [signed, h, Int.sign_eq_neg_one_of_neg h]
  · simp [signed]
  · simp [signed, h.not_gt, h.ne', Int.sign_eq_one_of_pos h]

def signedMul (n : ℕ) (a b : ℤ) : ℤ × ℕ :=
  let z := Binary.mul n a.natAbs b.natAbs
  (signed a (signed b z.1), z.2 + linear n)

theorem signedMul_fst {n : ℕ} {a b : ℤ} (ha : bitLength a.natAbs ≤ n)
    (hb : bitLength b.natAbs ≤ n) : (signedMul n a b).1 = a*b := by
  simp only [signedMul, Binary.mul_fst (small ha) (small hb), signed_eq, Int.natCast_mul]
  rw [mul_left_comm b.sign, Int.sign_mul_natAbs, ← mul_assoc, Int.sign_mul_natAbs]

theorem signedMul_bound (n : ℕ) (a b : ℤ) :
    (signedMul n a b).2 ≤ 192 * (n+1)^2 := by
  have h := Binary.mul_bound n a.natAbs b.natAbs
  have hl := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) (n+1)
  simp only [signedMul, linear_cost]
  omega

def fields (x : ℚ) := (x.num,x.den)

/-- A zero denominator gives the canonical zero, as for rational
division by zero. Otherwise both magnitude divisions are exact. -/
def reduced (n : ℕ) (a d : ℤ) : (ℤ × ℕ) × ℕ :=
  if d = 0 then ((0,1), linear n)
  else
    let g := Binary.gcd n d.natAbs a.natAbs
    let p := Binary.divMod n a.natAbs g.1
    let q := Binary.divMod n d.natAbs g.1
    ((signed d (signed a p.1.1), q.1.1), g.2 + p.2 + q.2 + linear n)

theorem reduced_fst {n : ℕ} {a d : ℤ} (ha : bitLength a.natAbs ≤ n)
    (hd : bitLength d.natAbs ≤ n) :
    (reduced n a d).1 = fields (Rat.divInt a d) := by
  by_cases h : d = 0
  · subst d
    simp [reduced, fields]
  obtain ⟨heq,hg⟩ := Binary.gcd_spec (small hd) (small ha)
  have hnat : (↑(d.gcd a) : ℤ) ∣ (a.natAbs : ℤ) := by
    rw [Int.gcd_eq_natAbs]
    exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  simp only [reduced, ite_eq_right h, Binary.divMod_fst (small ha) hg,
    Binary.divMod_fst (small hd) hg]
  simp only [heq, fields, Rat.num_divInt, Rat.den_divInt, ite_eq_right h,
    signed_eq, ← Int.gcd_eq_natAbs (a := d) (b := a)]
  rw [Int.natCast_ediv, ← Int.mul_ediv_assoc a.sign hnat, Int.sign_mul_natAbs,
    ← Int.mul_ediv_assoc d.sign (Int.gcd_dvd_right d a)]

theorem reduced_bound (n : ℕ) (a d : ℤ) : (reduced n a d).2 ≤ 832 * (n+1)^3 := by
  let g := Binary.gcd n d.natAbs a.natAbs
  have hg := Binary.gcd_bound n d.natAbs a.natAbs
  have ha := Binary.divMod_bound n a.natAbs g.1
  have hd := Binary.divMod_bound n d.natAbs g.1
  have h1 := Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) (n+1)
  have h2 : (n+1)^2 ≤ (n+1)^3 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  dsimp [g] at ha hd
  simp only [reduced, linear_cost]
  split <;> dsimp only <;> omega

/-- Both invariant proofs are erased. No normalization is performed here. -/
private def assemble (p : ℤ × ℕ) (h : ∃ x : ℚ, p = fields x) : ℚ :=
  ⟨p.1, p.2, by obtain ⟨x,rfl⟩ := h; exact x.den_ne_zero,
    by obtain ⟨x,rfl⟩ := h; exact x.reduced⟩

/-- The guard is for totality of the public routine on malformed sizes.
The proved routines always meet the guard on their prescribed inputs. -/
def reduce (n : ℕ) (a d : ℤ) : ℚ × ℕ :=
  if h : bitLength a.natAbs ≤ n ∧ bitLength d.natAbs ≤ n then
    let z := reduced n a d
    (assemble z.1 ⟨_, reduced_fst h.1 h.2⟩, z.2 + linear n)
  else (0, linear n)

theorem reduce_fst {n : ℕ} {a d : ℤ} (ha : bitLength a.natAbs ≤ n)
    (hd : bitLength d.natAbs ≤ n) :
    (reduce n a d).1 = Rat.divInt a d := by
  rw [reduce, dite_eq_left ⟨ha, hd⟩]
  exact Rat.ext (congrArg Prod.fst (reduced_fst ha hd))
    (congrArg Prod.snd (reduced_fst ha hd))

theorem reduce_bound (n : ℕ) (a d : ℤ) : (reduce n a d).2 ≤ 896 * (n+1)^3 := by
  have hb := reduced_bound n a d
  have hl := Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) (n+1)
  simp only [reduce, linear_cost]
  split <;> dsimp only <;> omega

/-- The two signed cross products are used for addition, subtraction,
division and order. The third product for addition is a separate call. -/
def cross (n : ℕ) (x y : ℚ) : (ℤ × ℤ) × ℕ :=
  let a := signedMul n x.num y.den
  let b := signedMul n y.num x.den
  ((a.1,b.1), a.2 + b.2 + linear n)

theorem cross_fst {n : ℕ} {x y : ℚ} (hx : Within x n) (hy : Within y n) :
    (cross n x y).1 = (x.num * (y.den : ℤ), y.num * (x.den : ℤ)) := by
  simp only [cross, signedMul_fst hx.1 (den_small hy), signedMul_fst hy.1 (den_small hx)]

theorem cross_bound (n : ℕ) (x y : ℚ) : (cross n x y).2 ≤ 448*(n+1)^2 := by
  have ha := signedMul_bound n x.num y.den
  have hb := signedMul_bound n y.num x.den
  have hl := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) (n+1)
  simp only [cross, linear_cost]
  omega

def plusMinus (takeSub : Bool) (n : ℕ) (x y : ℚ) : ℚ × ℕ :=
  let p := cross n x y
  let d := Binary.mul n x.den y.den
  let a := if takeSub then p.1.1 - p.1.2 else p.1.1 + p.1.2
  let q := reduce (work n) a d.1
  (q.1, p.2 + d.2 + q.2 + linear n)

def add := plusMinus false
def sub := plusMinus true

def mul (n : ℕ) (x y : ℚ) : ℚ × ℕ :=
  let p := signedMul n x.num y.num
  let d := Binary.mul n x.den y.den
  let q := reduce (work n) p.1 d.1
  (q.1, p.2 + d.2 + q.2 + linear n)

def div (n : ℕ) (x y : ℚ) : ℚ × ℕ :=
  let p := cross n x y
  let q := reduce (work n) p.1.1 p.1.2
  (q.1, p.2 + q.2 + linear n)

section Correct

variable {n : ℕ} {x y : ℚ} (hx : Within x n) (hy : Within y n)
include hx hy

private theorem common_den :
    bitLength ((↑(x.den * y.den : ℕ) : ℤ).natAbs) ≤ work n := by
  rw [Int.natAbs_natCast]
  exact Nat.le_succ_of_le (Widths.cross_products hx hy).2.2.2.1

theorem add_fst : (add n x y).1 = x+y := by
  have ha := (Widths.cross_products hx hy).1
  simp only [add, plusMinus, Bool.false_eq_true, ite_false, cross_fst hx hy,
    Binary.mul_fst (small hx.2) (small hy.2)]
  rw [reduce_fst (n := work n) ha (common_den hx hy), Rat.divInt_ofNat, Rat.add_def, Rat.normalize_eq_mkRat]

theorem sub_fst : (sub n x y).1 = x-y := by
  have ha := (Widths.cross_products hx hy).2.1
  simp only [sub, plusMinus, ite_true, cross_fst hx hy,
    Binary.mul_fst (small hx.2) (small hy.2)]
  rw [reduce_fst (n := work n) ha (common_den hx hy), Rat.divInt_ofNat, Rat.sub_def, Rat.normalize_eq_mkRat]

theorem mul_fst : (mul n x y).1 = x*y := by
  have ha := Nat.le_succ_of_le (Widths.cross_products hx hy).2.2.1
  simp only [mul, signedMul_fst hx.1 hy.1, Binary.mul_fst (small hx.2) (small hy.2)]
  rw [reduce_fst (n := work n) ha (common_den hx hy), Rat.divInt_ofNat, Rat.mul_def, Rat.normalize_eq_mkRat]

theorem div_fst : (div n x y).1 = x/y := by
  obtain ⟨ha,hb⟩ := Widths.comparison hx hy
  simp only [div, cross_fst hx hy]
  rw [reduce_fst (n := work n) (Nat.le_succ_of_le ha) (Nat.le_succ_of_le hb), Rat.divInt_eq_div,
    Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ← Rat.mul_den_eq_num,
    ← Rat.mul_den_eq_num, mul_assoc, mul_assoc, mul_comm (y.den : ℚ)]
  have hp : (x.den : ℚ) * y.den ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr x.den_ne_zero) (Nat.cast_ne_zero.mpr y.den_ne_zero)
  exact mul_div_mul_right _ _ hp

end Correct

/-- Order and equality compare signs and magnitudes after two products.
No common-denominator materialization or normalization is needed. -/
def le (n : ℕ) (x y : ℚ) : Bool × ℕ :=
  let p := cross n x y
  (decide (p.1.1 ≤ p.1.2), p.2 + linear n)

def lt (n : ℕ) (x y : ℚ) : Bool × ℕ :=
  let p := cross n x y
  (decide (p.1.1 < p.1.2), p.2 + linear n)

def equal (n : ℕ) (x y : ℚ) : Bool × ℕ :=
  let p := cross n x y
  (decide (p.1.1 = p.1.2), p.2 + linear n)

section Comparisons
variable {n : ℕ} {x y : ℚ} (hx : Within x n) (hy : Within y n)
include hx hy

theorem le_fst : (le n x y).1 = decide (x ≤ y) := by
  simp only [le, cross_fst hx hy, decide_eq_decide]
  have hp : (0 : ℚ) < x.den := Nat.cast_pos.mpr x.den_pos
  have hq : (0 : ℚ) < y.den := Nat.cast_pos.mpr y.den_pos
  rw [← Int.cast_le (R := ℚ), Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
    ← div_le_div_iff₀ hp hq, Rat.num_div_den, Rat.num_div_den]

theorem lt_fst : (lt n x y).1 = decide (x < y) := by
  simp only [lt, cross_fst hx hy, decide_eq_decide]
  have hp : (0 : ℚ) < x.den := Nat.cast_pos.mpr x.den_pos
  have hq : (0 : ℚ) < y.den := Nat.cast_pos.mpr y.den_pos
  rw [← Int.cast_lt (R := ℚ), Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast,
    ← div_lt_div_iff₀ hp hq, Rat.num_div_den, Rat.num_div_den]

theorem equal_fst : (equal n x y).1 = decide (x = y) := by
  simp only [equal, cross_fst hx hy, decide_eq_decide]
  exact Rat.eq_iff_mul_eq_mul.symm

end Comparisons

section Costs

private theorem reduce_work_bound (n : ℕ) (a d : ℤ) :
    (reduce (work n) a d).2 ≤ 7168 * (n+1)^3 := by
  refine (reduce_bound _ _ _).trans_eq ?_
  unfold work
  ring

private theorem aggregate {n a c r : ℕ} (ha : a ≤ 448*(n+1)^2)
    (hc : c ≤ 128*(n+1)^2) (hr : r ≤ 7168*(n+1)^3) :
    a + c + r + linear n ≤ cap n := by
  have h2 : (n+1)^2 ≤ (n+1)^3 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  have h1 := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) (n+1)
  rw [cap,linear_cost]
  omega

theorem plusMinus_bound (takeSub : Bool) (n : ℕ) (x y : ℚ) :
    (plusMinus takeSub n x y).2 ≤ cap n :=
  aggregate (cross_bound _ _ _) (Binary.mul_bound _ _ _) (reduce_work_bound _ _ _)

theorem add_bound (n : ℕ) (x y : ℚ) : (add n x y).2 ≤ cap n := plusMinus_bound false n x y

theorem sub_bound (n : ℕ) (x y : ℚ) : (sub n x y).2 ≤ cap n := plusMinus_bound true n x y

theorem mul_bound (n : ℕ) (x y : ℚ) : (mul n x y).2 ≤ cap n :=
  aggregate ((signedMul_bound _ _ _).trans (Nat.mul_le_mul_right _ (by decide)))
    (Binary.mul_bound _ _ _) (reduce_work_bound _ _ _)

theorem div_bound (n : ℕ) (x y : ℚ) : (div n x y).2 ≤ cap n := by
  have h := aggregate (cross_bound n x y) (c := 0) (Nat.zero_le _)
    (reduce_work_bound n (cross n x y).1.1 (cross n x y).1.2)
  rw [add_zero] at h
  exact h

theorem compare_bound (n : ℕ) (x y : ℚ) :
    (cross n x y).2 + linear n ≤ 512*(n+1)^2 := by
  have h := cross_bound n x y
  have hl := Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (n+1)
  rw [linear_cost]
  omega

theorem compare_cap (n : ℕ) (x y : ℚ) :
    (cross n x y).2 + linear n ≤ cap n := by
  apply (compare_bound n x y).trans
  exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (Nat.succ_pos n) (by decide))

theorem le_bound (n : ℕ) (x y : ℚ) : (le n x y).2 ≤ cap n := compare_cap _ _ _
theorem lt_bound (n : ℕ) (x y : ℚ) : (lt n x y).2 ≤ cap n := compare_cap _ _ _
theorem equal_bound (n : ℕ) (x y : ℚ) : (equal n x y).2 ≤ cap n := compare_cap _ _ _

end Costs

/-! Internal operand safety. MulSafe, DivSafe and GcdSafe track the
intermediate words of the three recursive binary programs. -/

def ReductionSafe (n : ℕ) (a d : ℤ) : Prop :=
  bitLength a.natAbs ≤ n ∧ bitLength d.natAbs ≤ n ∧
  (d ≠ 0 →
    let g := (Binary.gcd n d.natAbs a.natAbs).1
    Binary.GcdSafe n n d.natAbs a.natAbs ∧ Binary.Fits n g ∧
      Binary.DivSafe n g n a.natAbs ∧ Binary.DivSafe n g n d.natAbs ∧
      Binary.Fits n (Binary.divMod n a.natAbs g).1.1 ∧
      Binary.Fits n (Binary.divMod n d.natAbs g).1.1)

theorem reduction_safe {n : ℕ} {a d : ℤ}
    (ha : bitLength a.natAbs ≤ n) (hd : bitLength d.natAbs ≤ n) : ReductionSafe n a d := by
  refine ⟨ha,hd,?_⟩
  intro hd0
  let g := (Binary.gcd n d.natAbs a.natAbs).1
  have hg : g < 2^n := (Binary.gcd_spec (small hd) (small ha)).2
  have hg0 : g ≠ 0 := by
    unfold g
    rw [Binary.gcd_fst (small hd) (small ha)]
    exact (Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hd0)).ne'
  obtain ⟨hgs,hgf⟩ := Binary.gcd_safe (small hd) (small ha)
  obtain ⟨_,_,hqa,_,hpa⟩ := Binary.divMod_safe (small ha) hg
  obtain ⟨_,_,hqd,_,hpd⟩ := Binary.divMod_safe (small hd) hg
  exact ⟨hgs,hgf,hpa hg0,hpd hg0,hqa,hqd⟩

def ProductSafe (n a b : ℕ) : Prop :=
  Binary.MulSafe n b n a ∧ Binary.Fits n (Binary.mul n a b).1

/-- All four products used by the rational routines fit. So do the
actual signed pair inputs and every recursive step of the four reductions. -/
theorem safe {n : ℕ} {x y : ℚ} (hx : Within x n) (hy : Within y n) :
    let p := (cross n x y).1
    let d := (Binary.mul n x.den y.den).1
    let m := (signedMul n x.num y.num).1
    ProductSafe n x.num.natAbs y.den ∧ ProductSafe n y.num.natAbs x.den ∧
      ProductSafe n x.num.natAbs y.num.natAbs ∧ ProductSafe n x.den y.den ∧
      ReductionSafe (work n) (p.1 + p.2) d ∧ ReductionSafe (work n) (p.1 - p.2) d ∧
      ReductionSafe (work n) m d ∧ ReductionSafe (work n) p.1 p.2 := by
  obtain ⟨ha,hs,hm,_,_⟩ := Widths.cross_products hx hy
  obtain ⟨hl,hr⟩ := Widths.comparison hx hy
  simp only [cross_fst hx hy, Binary.mul_fst (small hx.2) (small hy.2), signedMul_fst hx.1 hy.1]
  exact ⟨Binary.mul_safe (small hx.1) (small hy.2),
    Binary.mul_safe (small hy.1) (small hx.2), Binary.mul_safe (small hx.1) (small hy.1),
    Binary.mul_safe (small hx.2) (small hy.2), reduction_safe ha (common_den hx hy),
    reduction_safe hs (common_den hx hy), reduction_safe (Nat.le_succ_of_le hm) (common_den hx hy),
    reduction_safe (Nat.le_succ_of_le hl) (Nat.le_succ_of_le hr)⟩

/-- A direct natural cast emits the pair (a,1) with no gcd. -/
def ofNat (n a : ℕ) : ℚ × ℕ :=
  (assemble ((a : ℤ),1) ⟨(a : ℚ), by simp [fields]⟩, linear n)

theorem ofNat_fst (n a : ℕ) : (ofNat n a).1 = (a : ℚ) := by
  apply Rat.ext
  · exact (Rat.num_natCast a).symm
  · exact (Rat.den_natCast a).symm

theorem ofNat_bound (n a : ℕ) : (ofNat n a).2 ≤ cap n := by
  have h := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) (n+1)
  change linear n ≤ _
  rw [linear_cost,cap]
  omega

end RatCost

/-! ## Automatic word selection and interface -/

inductive NatOp where
  | add | sub | mul | div | mod | min | max | gcd
  deriving DecidableEq, Repr

inductive RatOp where
  | add | sub | mul | div
  deriving DecidableEq, Repr

inductive NatCmp where
  | eq | le | lt
  deriving DecidableEq, Repr

inductive RatCmp where
  | eq | le | lt
  deriving DecidableEq, Repr

def NatOp.eval : NatOp → ℕ → ℕ → ℕ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)
  | .mod => (· % ·)
  | .min => Min.min
  | .max => Max.max
  | .gcd => Nat.gcd

def RatOp.eval : RatOp → ℚ → ℚ → ℚ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)

def NatCmp.eval : NatCmp → ℕ → ℕ → Bool
  | .eq, a, b => decide (a = b)
  | .le, a, b => decide (a ≤ b)
  | .lt, a, b => decide (a < b)

def RatCmp.eval : RatCmp → ℚ → ℚ → Bool
  | .eq, a, b => decide (a = b)
  | .le, a, b => decide (a ≤ b)
  | .lt, a, b => decide (a < b)

/-- One sign bit and two binary magnitudes. -/
def ratSize (q : ℚ) :=
  bitLength q.num.natAbs + bitLength q.den + 1

/-- Read the length of a self-delimited magnitude and copy its payload.
Four passes include the delimiter and the length-counter scan. -/
def readNat (a : ℕ) : ℕ × ℕ :=
  let n := bitLength a
  (n, 4 * (n+1))

/-- The two extra scans per field pair add lengths and allocate the
padded words. A signed fraction also reads its sign and copies both fields. -/
def readRat (x : ℚ) : ℕ × ℕ :=
  let a := readNat x.num.natAbs
  let d := readNat x.den
  let n := a.1 + d.1 + 1
  (n, a.2 + d.2 + 4 * Binary.scan n)

def readPair (a b : ℕ × ℕ) : ℕ × ℕ :=
  let n := a.1 + b.1
  (n, a.2 + b.2 + 2 * Binary.scan n)

@[simp] theorem readNat_fst (a : ℕ) : (readNat a).1 = bitLength a := rfl
@[simp] theorem readRat_fst (x : ℚ) : (readRat x).1 = ratSize x := rfl
@[simp] theorem readPair_fst (a b : ℕ × ℕ) : (readPair a b).1 = a.1 + b.1 := rfl

theorem readRat_cost (x : ℚ) : (readRat x).2 = 36 * (ratSize x + 1) := by
  unfold readRat readNat Binary.scan Binary.width ratSize
  dsimp only
  ring

theorem readPairNat_cost (a b : ℕ) :
    (readPair (readNat a) (readNat b)).2 ≤ 128 * (bitLength a + bitLength b + 1) := by
  simp only [readPair, readNat, Binary.scan, Binary.width]
  omega

theorem readPairRat_cost (x y : ℚ) :
    (readPair (readRat x) (readRat y)).2 ≤ 128 * (ratSize x + ratSize y + 1) := by
  simp only [readPair, readRat_cost, readRat_fst, Binary.scan, Binary.width]
  omega

theorem within_size (x : ℚ) : Within x (ratSize x) :=
  ⟨by unfold ratSize; omega, by unfold ratSize; omega⟩

theorem within_pair (x y : ℚ) :
    Within x (ratSize x + ratSize y) ∧ Within y (ratSize x + ratSize y) := by
  unfold Within ratSize
  omega

private theorem nat_pair (a b : ℕ) :
    a < 2 ^ (bitLength a + bitLength b) ∧ b < 2 ^ (bitLength a + bitLength b) :=
  ⟨(lt_pow_bitLength a).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)),
    (lt_pow_bitLength b).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))⟩

private theorem scan_cap (n : ℕ) : 4 * Binary.scan n ≤ 128 * (n + 1) ^ 2 := by
  rw [Binary.scan, Binary.width]
  have h := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) (n+1)
  omega

private theorem cubic {n k d : ℕ} (h : k ≤ 128 * (n+1)^2) (hd : 128 ≤ d) :
    k ≤ d * (n+1)^3 :=
  h.trans (Nat.mul_le_mul hd (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)))

/-- A common power bound for all word operations. The underlying
arithmetic bounds are cubic, with lower degrees for simpler operations. -/
private theorem uniform {n k r : ℕ} (hn : 0 < n) (hk : k ≤ 128 * (n+1))
    (hr : r ≤ 8192 * (n+1)^3) : k + r ≤ (n+2)^12 := by
  have h₁ := Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) (n+1)
  have h₂ : 16384 ≤ (n+2)^9 :=
    le_trans (by decide : 16384 ≤ 3^9) (Nat.pow_le_pow_left (by omega) _)
  have h₃ : (n+1)^3 ≤ (n+2)^3 := Nat.pow_le_pow_left (by omega) _
  calc
    k + r ≤ 16384 * (n+1)^3 := by omega
    _ ≤ (n+2)^9 * (n+2)^3 := Nat.mul_le_mul h₂ h₃
    _ = _ := (pow_add (n+2) 9 3).symm

private def natBody (n : ℕ) (op : NatOp) (a b : ℕ) : ℕ × ℕ :=
  match op with
  | .add => (a + b, Binary.scan n)
  | .sub => (a - b, Binary.scan n)
  | .mul => Binary.mul n a b
  | .div =>
    let z := Binary.divMod n a b
    (z.1.1, z.2 + Binary.scan n)
  | .mod =>
    let z := Binary.divMod n a b
    (z.1.2, z.2 + Binary.scan n)
  | .min => (if a ≤ b then a else b, 2 * Binary.scan n)
  | .max => (if a ≤ b then b else a, 2 * Binary.scan n)
  | .gcd => Binary.gcd n a b

def runNat (op : NatOp) (a b : ℕ) : ℕ × ℕ :=
  let s := readPair (readNat a) (readNat b)
  let r := natBody s.1 op a b
  (r.1, s.2 + r.2)

def cmpNat (op : NatCmp) (a b : ℕ) : Bool × ℕ :=
  let s := readPair (readNat a) (readNat b)
  (op.eval a b, s.2 + Binary.scan s.1)

@[simp] theorem runNat_fst (op : NatOp) (a b : ℕ) : (runNat op a b).1 = op.eval a b := by
  obtain ⟨ha,hb⟩ := nat_pair a b
  cases op <;>
    simp only [runNat, readPair_fst, readNat_fst, natBody, NatOp.eval,
      Binary.mul_fst ha hb, Binary.divMod_fst ha hb, Binary.gcd_fst ha hb]
  · exact (min_def a b).symm
  · exact (max_def a b).symm

@[simp] theorem cmpNat_fst (op : NatCmp) (a b : ℕ) :
    (cmpNat op a b).1 = op.eval a b := rfl

private theorem natBody_cost (n : ℕ) (op : NatOp) (a b : ℕ) :
    (natBody n op a b).2 ≤ 8192 * (n+1)^3 := by
  have hd := Binary.divMod_bound n a b
  have hm := Binary.mul_bound n a b
  have hg := Binary.gcd_bound n a b
  have hs := scan_cap n
  have ht : (n+1)^2 ≤ (n+1)^3 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  cases op <;> simp only [natBody] <;> omega

theorem runNat_cost (op : NatOp) (a b : ℕ) :
    (runNat op a b).2 ≤ (bitLength a + bitLength b + 2)^12 :=
  uniform (by unfold bitLength; omega) (readPairNat_cost a b) (natBody_cost _ op a b)

theorem cmpNat_cost (op : NatCmp) (a b : ℕ) :
    (cmpNat op a b).2 ≤ (bitLength a + bitLength b + 2)^12 := by
  refine uniform (by unfold bitLength; omega) (readPairNat_cost a b) (cubic ?_ (by decide))
  have h := scan_cap (bitLength a + bitLength b)
  simp only [readPair_fst, readNat_fst]
  omega

theorem runNat_size (op : NatOp) (a b : ℕ) :
    bitLength (runNat op a b).1 ≤ bitLength a + bitLength b + 1 := by
  rw [runNat_fst]
  have ha : bitLength a ≤ bitLength a + bitLength b + 1 := by omega
  have hb : bitLength b ≤ bitLength a + bitLength b + 1 := by omega
  cases op with
  | add =>
    obtain ⟨h₁,h₂⟩ := nat_pair a b
    apply bitLength_le (by omega)
    simp only [pow_succ,NatOp.eval]
    omega
  | sub => exact (bitLength_mono (Nat.sub_le a b)).trans ha
  | mul => exact Nat.le_succ_of_le (bitLength_mul_le a b)
  | div => exact (bitLength_mono (Nat.div_le_self a b)).trans ha
  | mod => exact (bitLength_mono (Nat.mod_le a b)).trans ha
  | min => exact (bitLength_mono (min_le_left a b)).trans ha
  | max =>
    rw [NatOp.eval, max_def]
    split <;> assumption
  | gcd =>
    by_cases hz : a = 0
    · rw [NatOp.eval,hz,Nat.gcd_zero_left]
      omega
    · exact (bitLength_mono (Nat.gcd_le_left b (Nat.pos_of_ne_zero hz))).trans ha

theorem nat_safe (a b : ℕ) :
    let n := bitLength a + bitLength b
    Binary.MulSafe n b n a ∧ (b ≠ 0 → Binary.DivSafe n b n a) ∧
      Binary.GcdSafe n n a b := by
  obtain ⟨ha,hb⟩ := nat_pair a b
  exact ⟨(Binary.mul_safe ha hb).1, (Binary.divMod_safe ha hb).2.2.2.2,
    (Binary.gcd_safe ha hb).1⟩

private def ratBody (n : ℕ) (op : RatOp) (x y : ℚ) : ℚ × ℕ :=
  match op with
  | .add => RatCost.add n x y
  | .sub => RatCost.sub n x y
  | .mul => RatCost.mul n x y
  | .div => RatCost.div n x y

private def ratTest (n : ℕ) (op : RatCmp) (x y : ℚ) : Bool × ℕ :=
  match op with
  | .eq => RatCost.equal n x y
  | .le => RatCost.le n x y
  | .lt => RatCost.lt n x y

def runRat (op : RatOp) (x y : ℚ) : ℚ × ℕ :=
  let s := readPair (readRat x) (readRat y)
  let r := ratBody s.1 op x y
  (r.1, s.2 + r.2)

def cmpRat (op : RatCmp) (x y : ℚ) : Bool × ℕ :=
  let s := readPair (readRat x) (readRat y)
  let r := ratTest s.1 op x y
  (r.1, s.2 + r.2)

@[simp] theorem runRat_fst (op : RatOp) (x y : ℚ) : (runRat op x y).1 = op.eval x y := by
  obtain ⟨hx,hy⟩ := within_pair x y
  cases op <;> simp only [runRat, ratBody, RatOp.eval, readPair_fst, readRat_fst,
    RatCost.add_fst hx hy, RatCost.sub_fst hx hy, RatCost.mul_fst hx hy, RatCost.div_fst hx hy]

@[simp] theorem cmpRat_fst (op : RatCmp) (x y : ℚ) : (cmpRat op x y).1 = op.eval x y := by
  obtain ⟨hx,hy⟩ := within_pair x y
  cases op <;> simp only [cmpRat, ratTest, RatCmp.eval, readPair_fst, readRat_fst,
    RatCost.equal_fst hx hy, RatCost.le_fst hx hy, RatCost.lt_fst hx hy]

private theorem ratBody_cost (n : ℕ) (op : RatOp) (x y : ℚ) :
    (ratBody n op x y).2 ≤ RatCost.cap n := by
  cases op with
  | add => exact RatCost.add_bound ..
  | sub => exact RatCost.sub_bound ..
  | mul => exact RatCost.mul_bound ..
  | div => exact RatCost.div_bound ..

private theorem ratTest_cost (n : ℕ) (op : RatCmp) (x y : ℚ) :
    (ratTest n op x y).2 ≤ RatCost.cap n := by
  cases op with
  | eq => exact RatCost.equal_bound ..
  | le => exact RatCost.le_bound ..
  | lt => exact RatCost.lt_bound ..

theorem runRat_cost (op : RatOp) (x y : ℚ) :
    (runRat op x y).2 ≤ (ratSize x + ratSize y + 2)^12 :=
  uniform (by unfold ratSize; omega) (readPairRat_cost x y) (ratBody_cost _ op x y)

theorem cmpRat_cost (op : RatCmp) (x y : ℚ) :
    (cmpRat op x y).2 ≤ (ratSize x + ratSize y + 2)^12 :=
  uniform (by unfold ratSize; omega) (readPairRat_cost x y) (ratTest_cost _ op x y)

theorem runRat_within (op : RatOp) (x y : ℚ) :
    Within (runRat op x y).1 (2 * (ratSize x + ratSize y) + 1) := by
  obtain ⟨hx,hy⟩ := within_pair x y
  apply Widths.scalar hx hy
  rw [runRat_fst]
  cases op <;> simp [RatOp.eval, Widths.Arithmetic]

theorem runRat_size (op : RatOp) (x y : ℚ) :
    ratSize (runRat op x y).1 ≤ 4 * (ratSize x + ratSize y) + 3 := by
  obtain ⟨ha,hd⟩ := runRat_within op x y
  unfold ratSize at *
  omega

/-- The dynamic widths discharge the guards in the reduction routines
and all the safety conditions on products, quotients and gcd calls. -/
theorem rat_safe (x y : ℚ) :
    let n := ratSize x + ratSize y
    let p := (RatCost.cross n x y).1
    let d := (Binary.mul n x.den y.den).1
    let m := (RatCost.signedMul n x.num y.num).1
    RatCost.ProductSafe n x.num.natAbs y.den ∧ RatCost.ProductSafe n y.num.natAbs x.den ∧
      RatCost.ProductSafe n x.num.natAbs y.num.natAbs ∧ RatCost.ProductSafe n x.den y.den ∧
      RatCost.ReductionSafe (RatCost.work n) (p.1 + p.2) d ∧
      RatCost.ReductionSafe (RatCost.work n) (p.1 - p.2) d ∧
      RatCost.ReductionSafe (RatCost.work n) m d ∧
      RatCost.ReductionSafe (RatCost.work n) p.1 p.2 :=
  RatCost.safe (within_pair x y).1 (within_pair x y).2

def ofNat (a : ℕ) : ℚ × ℕ :=
  let n := readNat a
  let r := RatCost.ofNat n.1 a
  (r.1,n.2 + r.2)

@[simp] theorem ofNat_fst (a : ℕ) : (ofNat a).1 = (a : ℚ) := RatCost.ofNat_fst (bitLength a) a

theorem ofNat_cost (a : ℕ) : (ofNat a).2 ≤ (bitLength a + 2)^12 :=
  uniform (by unfold bitLength; omega) (by simp only [readNat]; omega)
    (RatCost.ofNat_bound (bitLength a) a)

theorem ofNat_size (a : ℕ) : ratSize (ofNat a).1 = bitLength a + 2 := by
  simp [ratSize, bitLength]

def numerator (x : ℚ) : ℕ × ℕ :=
  let n := readRat x
  (x.num.natAbs,n.2 + Binary.scan n.1)

def denominator (x : ℚ) : ℕ × ℕ :=
  let n := readRat x
  (x.den,n.2 + Binary.scan n.1)

def negative (x : ℚ) : Bool × ℕ :=
  let n := readRat x
  (decide (x.num < 0),n.2 + Binary.scan n.1)

@[simp] theorem numerator_fst (x : ℚ) : (numerator x).1 = x.num.natAbs := rfl
@[simp] theorem denominator_fst (x : ℚ) : (denominator x).1 = x.den := rfl
@[simp] theorem negative_fst (x : ℚ) : (negative x).1 = decide (x.num < 0) := rfl

theorem numerator_size (x : ℚ) : bitLength (numerator x).1 ≤ ratSize x := (within_size x).1
theorem denominator_size (x : ℚ) : bitLength (denominator x).1 ≤ ratSize x := (within_size x).2

private theorem field_cost (x : ℚ) :
    (readRat x).2 + Binary.scan (readRat x).1 ≤ (ratSize x + 2)^12 := by
  rw [readRat_fst,readRat_cost]
  exact uniform (by unfold ratSize; omega) (by omega)
    (cubic (by have := scan_cap (ratSize x); omega) (by decide))

theorem numerator_cost (x : ℚ) : (numerator x).2 ≤ (ratSize x + 2)^12 := field_cost x
theorem denominator_cost (x : ℚ) : (denominator x).2 ≤ (ratSize x + 2)^12 := field_cost x
theorem negative_cost (x : ℚ) : (negative x).2 ≤ (ratSize x + 2)^12 := field_cost x

/-! ## Direct bounds for composition with a larger evaluator -/

theorem runNat_cubic (op : NatOp) (a b : ℕ) :
    (runNat op a b).2 ≤ 8320 * (bitLength a + bitLength b + 1)^3 := by
  let n := bitLength a + bitLength b
  have hh := readPairNat_cost a b
  have h := natBody_cost n op a b
  have hl := Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) (n+1)
  change (readPair (readNat a) (readNat b)).2 + (natBody n op a b).2 ≤ 8320 * (n+1)^3
  change _ ≤ 128 * (n+1) at hh
  omega

theorem cmpNat_linear (op : NatCmp) (a b : ℕ) :
    (cmpNat op a b).2 ≤ 136 * (bitLength a + bitLength b + 1) := by
  have hh := readPairNat_cost a b
  simp only [cmpNat, readPair_fst, readNat_fst, Binary.scan, Binary.width]
  omega

theorem runRat_cubic (op : RatOp) (x y : ℚ) :
    (runRat op x y).2 ≤ 8320 * (ratSize x + ratSize y + 1)^3 := by
  let n := ratSize x + ratSize y
  have hh := readPairRat_cost x y
  have h := ratBody_cost n op x y
  have hl := Nat.le_self_pow (by decide : (3 : ℕ) ≠ 0) (n+1)
  change (readPair (readRat x) (readRat y)).2 + (ratBody n op x y).2 ≤ 8320 * (n+1)^3
  change _ ≤ 128 * (n+1) at hh
  unfold RatCost.cap at h
  omega

theorem cmpRat_quadratic (op : RatCmp) (x y : ℚ) :
    (cmpRat op x y).2 ≤ 640 * (ratSize x + ratSize y + 1)^2 := by
  let n := ratSize x + ratSize y
  have hh := readPairRat_cost x y
  have h : (ratTest n op x y).2 ≤ 512 * (n+1)^2 := by
    cases op <;> exact RatCost.compare_bound n x y
  have hl := Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) (n+1)
  change (readPair (readRat x) (readRat y)).2 + (ratTest n op x y).2 ≤ 640 * (n+1)^2
  change _ ≤ 128 * (n+1) at hh
  omega

theorem ofNat_linear (a : ℕ) : (ofNat a).2 = 68 * (bitLength a + 1) := by
  simp only [ofNat, readNat, RatCost.ofNat, RatCost.linear_cost]
  omega

theorem nat_io_safe (op : NatOp) (a b : ℕ) :
    let n := bitLength a + bitLength b
    Binary.Fits n n ∧ Binary.Fits n a ∧ Binary.Fits n b ∧
    Binary.Fits n (runNat op a b).1 := by
  obtain ⟨ha,hb⟩ := nat_pair a b
  refine ⟨Binary.fits_input Nat.lt_two_pow_self, Binary.fits_input ha, Binary.fits_input hb, ?_⟩
  apply (lt_pow_bitLength _).trans_le
  apply Nat.pow_le_pow_right (by decide)
  have h := runNat_size op a b
  unfold Binary.width
  omega

end KSum.WordOps
