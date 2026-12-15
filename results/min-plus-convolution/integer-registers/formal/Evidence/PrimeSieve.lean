import MinPlus.Batch
import Evidence.PrimeImports

/-!
A deterministic, single-modulus setup for the band algorithm.

The table of flags is initialized once. In the two marking loops it is
linearly threaded, so a write replaces one bit in place. The flags are
then only read. The scan uses the *same* flags to factor the order.

Each `tick n` pays for a basic block on ordinary binary data: fewer
than 64 scalar operations including guard, loop control, stack and
indexed memory. Scalar arithmetic, including multiplication and division
with remainder, is charged quadratically. The lane allowance includes
addresses of the n+1 flags, counters, pointers, calls and returns. The
loops can use one word per index and constant words per active frame.
Products in a marking step and in modular powering are explicitly
metered, independently of the final residue. No long register is used.
-/

namespace MinPlus.PrimeSetup
open RealT4

def tick (n : ℕ) := (64 * (bits n + 8))^3

theorem tick_mono {m n : ℕ} (h : m ≤ n) : tick m ≤ tick n :=
  Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right (bits_mono h) _)) _

/-- Write the multiples d·2 through d·(k+1). -/
def strike (n d : ℕ) (a : Array Bool) : ℕ → Run (Array Bool)
  | 0 => ⟨a, tick n⟩
  | k+1 =>
    let w := strike n d a k
    let x := d*(k+2)
    ⟨w.val.setIfInBounds x true, w.cost + tick (max n x)⟩

theorem strike_flag (n d : ℕ) (a : Array Bool) (k i : ℕ) :
    (strike n d a k).val[i]? = some false ↔
    a[i]? = some false ∧ ∀ j, 2 ≤ j → j ≤ k+1 → d*j ≠ i := by
  induction k with
  | zero => simp [strike]; omega
  | succ k ih =>
    simp only [strike, Array.getElem?_setIfInBounds]
    by_cases e : d*(k+2) = i
    · rw [ite_eq_left e]
      constructor
      · split <;> simp
      · intro h
        exact (h.2 (k+2) (by omega) le_rfl e).elim
    · rw [ite_eq_right e, ih]
      refine and_congr_right fun _ => ⟨?_, ?_⟩
      · intro h j hj hj'
        by_cases t : j = k+2
        · exact t.symm ▸ e
        exact h j hj (by omega)
      · intro h j hj hj'
        exact h j hj (by omega)

theorem strike_cost {n d k : ℕ} (a : Array Bool) (h : k ≤ n/d - 1) :
    (strike n d a k).cost ≤ (k+1)*tick n := by
  induction k with
  | zero => simp [strike]
  | succ k ih =>
    have hx : d * (k+2) ≤ n :=
      (Nat.mul_le_mul_left d (show k+2 ≤ n/d by omega)).trans (Nat.mul_div_le _ _)
    simp only [strike, max_eq_left hx]
    rw [Nat.succ_mul (k+1)]
    exact Nat.add_le_add_right (ih (by omega)) _

/-- Sweep all divisors 2,...,t+1. No primality test is used here. -/
def rows (n : ℕ) (a : Array Bool) : ℕ → Run (Array Bool)
  | 0 => ⟨a, tick n⟩
  | t+1 =>
    let u := rows n a t
    let d := t+2
    let v := strike n d u.val (n/d-1)
    ⟨v.val, u.cost + v.cost + tick (max n d)⟩

theorem rows_val (n t : ℕ) (a : Array Bool) :
    (rows n a (t+1)).val = (strike n (t+2) (rows n a t).val (n/(t+2)-1)).val := by
  rw [rows]

theorem rows_flag (n : ℕ) (a : Array Bool) (t i : ℕ) (hi : i ≤ n) :
    (rows n a t).val[i]? = some false ↔
    a[i]? = some false ∧ ∀ d, 2 ≤ d → d ≤ t+1 → ∀ j, 2 ≤ j → d*j ≠ i := by
  induction t with
  | zero => simp [rows]; omega
  | succ t ih =>
    rw [rows_val, strike_flag, ih]
    constructor
    · rintro ⟨⟨ha,hu⟩,hv⟩
      refine ⟨ha, ?_⟩
      intro d hd hd' j hj he
      by_cases e : d = t+2
      · subst d
        have hj' : j ≤ n/(t+2) := (Nat.le_div_iff_mul_le (by omega)).mpr
          (by rw [Nat.mul_comm, he]; exact hi)
        exact hv j hj (by omega) he
      exact hu d hd (by omega) j hj he
    · rintro ⟨ha,hu⟩
      exact ⟨⟨ha,fun d hd hd' => hu d hd (by omega)⟩,
        fun j hj _ => hu (t+2) (by omega) le_rfl j hj⟩

def sieve (n : ℕ) : Run (Array Bool) :=
  let w := rows n (Array.replicate (n+1) false) (n-1)
  ⟨w.val, w.cost + (n+2)*tick n⟩

theorem sieve_val (n : ℕ) :
    (sieve n).val = (rows n (Array.replicate (n+1) false) (n-1)).val := by
  rw [sieve]

theorem sieve_flag {n i : ℕ} (hi : 2 ≤ i) (hin : i ≤ n) :
    (sieve n).val[i]? = some false ↔ i.Prime := by
  rw [sieve_val, rows_flag _ _ _ _ hin]
  simp only [Array.getElem?_replicate,
    ite_eq_left (show i < n+1 by omega), true_and, Nat.prime_def_lt', hi]
  constructor
  · intro h d hd hdi e
    obtain ⟨j,hj⟩ := e
    have hj2 : 2 ≤ j := by
      by_contra! l
      have hj' := Nat.mul_le_mul_left d (show j ≤ 1 by omega)
      rw [Nat.mul_one,← hj] at hj'
      omega
    exact h d hd (by omega) j hj2 hj.symm
  · intro h d hd _ j hj e
    have l : d < i := by
      rw [← e]
      simpa using Nat.mul_lt_mul_of_pos_left (show 1 < j by omega) (by omega : 0 < d)
    exact h d hd l ⟨j,e.symm⟩

/-- An integer harmonic sum, used for analysis only. -/
def visits (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => visits n t + n/(t+1)

theorem visits_tail {n s t : ℕ} (h : s ≤ t) :
    visits n t ≤ visits n s + (t-s)*(n/(s+1)) := by
  induction t, h using Nat.le_induction with
  | base => simp
  | succ t h ih =>
    rw [visits, show t+1-s=t-s+1 by omega, Nat.succ_mul, ← Nat.add_assoc]
    exact Nat.add_le_add ih (Nat.div_le_div_left (by omega) (by omega))

theorem visits_le (n t : ℕ) : visits n t ≤ bits t * n := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h : 2 ≤ t
    · have ht : t/2 < t := by omega
      have bound := visits_tail (n:=n) ht.le
      have hb : (t - t/2)*(n/(t/2+1)) ≤ n :=
        (Nat.mul_le_mul_right _ (show t - t/2 ≤ t/2+1 by omega)).trans (Nat.mul_div_le _ _)
      have e : bits t = bits (t/2) + 1 := by
        unfold bits
        rw [Nat.log2_def t, ite_eq_left h]
      rw [e,Nat.succ_mul]
      exact bound.trans (Nat.add_le_add (ih _ ht) hb)
    · rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl <;>
        simp [visits, show bits 1 = 1 by decide]

theorem rows_cost {n t : ℕ} (a : Array Bool) (ht : t+1 ≤ n) :
    (rows n a t).cost ≤ (1+2*t+visits n t)*tick n := by
  induction t with
  | zero => simp [rows,visits]
  | succ t ih =>
    simp only [rows, max_eq_left ht]
    have h := strike_cost (n:=n) (d:=t+2) (rows n a t).val (k:=n/(t+2)-1) le_rfl
    have u := Nat.div_le_div_left (a:=n) (show t+1 ≤ t+2 by omega) (by omega)
    apply (Nat.add_le_add_right (Nat.add_le_add (ih (by omega)) h) (tick n)).trans
    rw [← Nat.add_mul, ← Nat.succ_mul, visits]
    have := (Nat.sub_le (n/(t+2)) 1).trans u
    exact Nat.mul_le_mul_right _ (by omega)

theorem sieve_cost {n : ℕ} (hn : 1 ≤ n) :
    (sieve n).cost ≤ (bits n+6)*n*tick n := by
  refine (Nat.add_le_add_right (rows_cost (n:=n) (t:=n-1)
    (Array.replicate (n+1) false) (by omega)) ((n+2)*tick n)).trans ?_
  rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  have h := (visits_le n (n-1)).trans
    (Nat.mul_le_mul_right n (bits_mono (show n-1 ≤ n by omega)))
  rw [Nat.add_mul]
  omega

end MinPlus.PrimeSetup
