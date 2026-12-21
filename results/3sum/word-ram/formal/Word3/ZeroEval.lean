import Word3.ZeroBounds

/-!
Instrument the recovery computation. One local operation denotes a list constructor or
case, a scalar moment access, an index increment, or one integer arithmetic/comparison
operation. The accounting is for these explicit operations, before translating control,
memory allocation, addressing, and integer primitives into Word RAM instructions.
Counters are observations, not values that must be computed by the algorithm.
-/

namespace Word3.Zero

structure Measured (α : Type) where
  value : α
  work : ℕ
  high : ℕ
  last : ℕ

/-- Run the polynomial recurrence, tracking all signed temporaries and read indices.
    At a cons, count the list case, increment, product, and subtraction. -/
def evalRoots (m : ℕ → ℤ) : List ℕ → ℕ → Measured ℤ
  | [], j => ⟨m j, 2, (m j).natAbs, j⟩
  | t :: ts, j =>
    let x := evalRoots m ts j
    let y := evalRoots m ts (j+1)
    let p := (t : ℤ) * x.value
    let q := p - y.value
    ⟨q, x.work + y.work + 4,
      max (max x.high y.high) (max t (max p.natAbs q.natAbs)), max x.last y.last⟩

theorem evalRoots_value (m : ℕ → ℤ) (ts : List ℕ) (j : ℕ) :
    (evalRoots m ts j).value = applyRoots m ts j := by
  induction ts generalizing j with
  | nil => rfl
  | cons t ts ih => simp only [evalRoots, applyRoots, ih]

theorem evalRoots_work (m : ℕ → ℤ) (ts : List ℕ) (j : ℕ) :
    (evalRoots m ts j).work + 4 = 6 * 2^ts.length := by
  induction ts generalizing j with
  | nil => rfl
  | cons t ts ih =>
    simp only [evalRoots, List.length_cons, Nat.pow_succ]
    have hx := ih j
    have hy := ih (j+1)
    omega

theorem evalRoots_last (m : ℕ → ℤ) (ts : List ℕ) (j : ℕ) :
    (evalRoots m ts j).last = j + ts.length := by
  induction ts generalizing j with
  | nil => rfl
  | cons t ts ih =>
    simp only [evalRoots, List.length_cons, ih]
    omega

theorem evalRoots_self (m : ℕ → ℤ) (ts : List ℕ) (j : ℕ) :
    (evalRoots m ts j).value.natAbs ≤ (evalRoots m ts j).high := by
  cases ts with
  | nil => exact le_rfl
  | cons => simp only [evalRoots]; omega

theorem evalRoots_high {m : ℕ → ℤ} {ts : List ℕ} {j P B : ℕ}
    (hp : 1 ≤ P) (ht : ∀ t ∈ ts, t ≤ B)
    (hm : ∀ l ≤ j + ts.length, (m l).natAbs ≤ P) :
    (evalRoots m ts j).high ≤ P * (B+1)^ts.length := by
  induction ts generalizing j with
  | nil => simpa [evalRoots] using hm j (Nat.le_refl _)
  | cons t ts ih =>
    have hu := ht t (by simp)
    have hv : ∀ s ∈ ts, s ≤ B := fun s hs => ht s (List.mem_cons_of_mem _ hs)
    simp only [List.length_cons] at hm
    have hx := ih (j := j) hv (fun l hl => hm l (by omega))
    have hy := ih (j := j+1) hv (fun l hl => hm l (by omega))
    have hx' := (evalRoots_self m ts j).trans hx
    have hy' := (evalRoots_self m ts (j+1)).trans hy
    have hm' : ((t : ℤ) * (evalRoots m ts j).value).natAbs ≤ B * (P * (B+1)^ts.length) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul hu hx'
    have hs := Int.natAbs_sub_le ((t : ℤ) * (evalRoots m ts j).value)
      (evalRoots m ts (j+1)).value
    have hp' : 1 ≤ P * (B+1)^ts.length := Nat.mul_pos hp (Nat.one_le_pow _ _ (by omega))
    have ht' : t ≤ B * (P * (B+1)^ts.length) :=
      hu.trans (by simpa using Nat.mul_le_mul_left B hp')
    have hstep : P * (B+1)^(ts.length+1) =
        B * (P * (B+1)^ts.length) + P * (B+1)^ts.length := by rw [pow_succ]; ring
    simp only [evalRoots, List.length_cons, hstep]
    omega

def evalDenom : List ℕ → Measured ℤ
  | [] => ⟨1, 1, 1, 0⟩
  | t :: ts =>
    let y := evalDenom ts
    let p := (t : ℤ) * y.value
    ⟨p, y.work + 2, max t (max y.high p.natAbs), 0⟩

theorem evalDenom_value (ts : List ℕ) : (evalDenom ts).value = denom ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [evalDenom, denom, ih]

theorem evalDenom_work (ts : List ℕ) : (evalDenom ts).work = 2*ts.length + 1 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [evalDenom, ih, List.length_cons]; omega

theorem evalDenom_self (ts : List ℕ) : (evalDenom ts).value.natAbs ≤ (evalDenom ts).high := by
  cases ts with
  | nil => exact le_rfl
  | cons => simp only [evalDenom]; omega

theorem evalDenom_high {ts : List ℕ} {B : ℕ} (ht : ∀ t ∈ ts, t ≤ B) :
    (evalDenom ts).high ≤ (B+1)^ts.length := by
  induction ts with
  | nil => simp [evalDenom]
  | cons t ts ih =>
    have hu := ht t (by simp)
    have hv := ih (fun s hs => ht s (List.mem_cons_of_mem _ hs))
    have hx := (evalDenom_self ts).trans hv
    have hm : ((t : ℤ) * (evalDenom ts).value).natAbs ≤ B * (B+1)^ts.length := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.mul_le_mul hu hx
    have hp : t ≤ B * (B+1)^ts.length :=
      hu.trans (by simpa using Nat.mul_le_mul_left B (Nat.one_le_pow ts.length (B+1) (by omega)))
    simp only [evalDenom, List.length_cons, Nat.pow_succ', Nat.succ_mul]
    omega

/-- Filtering: one case per list node, one comparison per element, one cons per kept root. -/
def evalChannel (ts : List ℕ) (v : ℕ → ℤ) : Measured ℤ :=
  let rs := positiveRoots ts
  let x := evalRoots v rs 0
  let y := evalDenom rs
  let q := x.value / y.value
  ⟨q, (2*ts.length + 1 + rs.length) + x.work + y.work + 1,
    max x.high (max y.high q.natAbs), x.last⟩

theorem evalChannel_value (ts : List ℕ) (v : ℕ → ℤ) :
    (evalChannel ts v).value = readChannel ts v := by
  simp only [evalChannel, readChannel, evalDenom_value, evalRoots_value]

def channelWork (K : ℕ) : ℕ := 5*K + 3 + 6*2^K

theorem evalChannel_bounds {B K P : ℕ} {ts : List ℕ} {v : ℕ → ℤ}
    (ht : ts ∈ tuples B K) (hp : 1 ≤ P) (hv : ∀ l ≤ K, (v l).natAbs ≤ P) :
    (evalChannel ts v).work ≤ channelWork K ∧
    (evalChannel ts v).high ≤ P * (B+1)^K ∧ (evalChannel ts v).last ≤ K := by
  obtain ⟨hl, hb⟩ := mem_tuples.mp ht
  have hn : (positiveRoots ts).length ≤ K := hl ▸ List.length_filter_le _ ts
  have hpos : ∀ t ∈ positiveRoots ts, t ≤ B := fun t h => hb t (List.mem_filter.mp h).1
  have hx := evalRoots_high (m := v) (j := 0) hp hpos (fun i hi => hv i (by omega))
  have hy := evalDenom_high hpos
  have hz := (Int.natAbs_ediv_le_natAbs (evalRoots v (positiveRoots ts) 0).value
    (evalDenom (positiveRoots ts)).value).trans ((evalRoots_self _ _ _).trans hx)
  have hpow := Nat.pow_le_pow_right (n := B+1) (by omega) hn
  have hmul := Nat.mul_le_mul_left P hpow
  have hy' := hy.trans (hpow.trans (by simpa using Nat.mul_le_mul_right ((B+1)^K) hp :
    (B+1)^K ≤ P * (B+1)^K))
  have hpow' := Nat.pow_le_pow_right (n := 2) (by decide) hn
  have hw := evalRoots_work v (positiveRoots ts) 0
  simp only [evalChannel, channelWork, evalDenom_work, evalRoots_last]
  omega

end Word3.Zero
