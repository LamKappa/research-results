import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A weak linear minimizer for unit-box comparators. Its trial vector
and the descent direction are calculated without a comparison solution.
No ellipsoid or exact optimizer is postulated. -/
namespace DD.LLP
open Finset
variable {I K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def dot (J : Finset I) (a x : I → K) : K := ∑ i ∈ J, a i*x i
def squareDist (J : Finset I) (x z : I → K) : K := ∑ i ∈ J, (x i-z i)^2
def push (δ : K) (a x : I → K) := fun i => max 0 (x i+δ*a i)
def tame (J : Finset I) (a : I → K) := ∀ i ∈ J, -2 ≤ a i ∧ a i ≤ 2
def fits (J : Finset I) (rules : List ((I → K) × K)) (ε : K) (x : I → K) :=
  ∀ r ∈ rules, r.2 ≤ dot J r.1 x + ε

variable {J : Finset I} {x a z : I → K} {δ ε : K}

theorem push_sq (t u s d : K) (hu : 0 ≤ u) (hs : -2 ≤ s) (hr : s ≤ 2) :
    (max 0 (t+d*s)-u)^2 ≤ (t-u)^2 + 2*d*(s*t-s*u) + 4*d^2 := by
  have m := mul_nonneg (sq_nonneg d) (mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hr))
  rcases le_total 0 (t+d*s) with h|h
  · rw [max_eq_right h];linarith only [m]
  · rw [max_eq_left h]
    linarith only [m,sq_nonneg (t+d*s),mul_nonpos_of_nonpos_of_nonneg h hu]

theorem progress (hz : ∀ i ∈ J, 0 ≤ z i) (a2 : tame J a) (d : 0 < δ)
    (small : 4*J.card*δ ≤ ε)
    (better : dot J a x + ε < dot J a z) :
    squareDist J (push δ a x) z + δ*ε ≤ squareDist J x z := by
  have u : squareDist J (push δ a x) z ≤
      squareDist J x z + 2*δ * (dot J a x-dot J a z) + J.card*(4*δ^2) := by
    have s := Finset.sum_le_sum (s:=J) (fun i hi => push_sq (x i) (z i) (a i) δ
      (hz i hi) (a2 i hi).1 (a2 i hi).2)
    simp only [sum_add_distrib, ← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at s
    rw [mul_left_comm (J.card:K) (4:K) (δ^2)]
    exact s
  linarith only [u,mul_le_mul_of_nonneg_right small d.le,
    mul_lt_mul_of_pos_left better d]

def test (J : Finset I) (ε : K) (x : I → K) (r : (I → K) × K) : Bool :=
  decide (dot J r.1 x + ε < r.2)

/-- One fixed-length pass. Failed feasibility steps do not produce candidates.
On feasible steps descend along the negative objective. -/
def trials (J : Finset I) (R : List ((I → K) × K)) (c : I → K) (ε δ : K) :
    ℕ → (I → K) → List (I → K)
  | 0, _ => []
  | n+1, x =>
    match R.find? (test J ε x) with
    | none => x :: trials J R c ε δ n (push δ (fun i => -c i) x)
    | some row => trials J R c ε δ n (push δ row.1 x)

variable {R : List ((I → K) × K)} {c : I → K}

omit [IsStrictOrderedRing K] in
theorem members (n : ℕ) (hx : ∀ i ∈ J, 0 ≤ x i) {y : I → K}
    (mem : y ∈ trials J R c ε δ n x) : fits J R ε y ∧ ∀ i ∈ J, 0 ≤ y i := by
  induction n generalizing x with
  | zero => simp [trials] at mem
  | succ n ih =>
    rw [trials] at mem
    split at mem
    · rename_i none
      rcases List.mem_cons.mp mem with eq|later
      · subst y
        exact ⟨fun i hi => le_of_not_gt (fun lt =>
          List.find?_eq_none.mp none i hi (decide_eq_true lt)),hx⟩
      exact ih (fun _ _ => le_max_left ..) later
    · exact ih (fun _ _ => le_max_left ..) mem

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem dot_neg (J : Finset I) (x c : I → K) :
    dot J (fun i => -c i) x = -dot J c x := by simp [dot,sum_neg_distrib]

theorem successful (tameR : ∀ r ∈ R, tame J r.1) (tc : tame J c)
    (hz : ∀ i ∈ J, 0 ≤ z i) (ok : fits J R 0 z)
    (d : 0 < δ) (small : 4*J.card*δ ≤ ε)
    (n : ℕ) (close : squareDist J x z < (n:K)*δ*ε) :
    ∃ y ∈ trials J R c ε δ n x, dot J c y ≤ dot J c z + ε := by
  induction n generalizing x with
  | zero =>
    have nn : 0 ≤ squareDist J x z := sum_nonneg (fun _ _ => sq_nonneg _)
    simp at close
    exact (not_lt_of_ge nn close).elim
  | succ n ih =>
    rw [Nat.cast_succ] at close
    rw [trials]
    split
    · by_cases h : dot J c x ≤ dot J c z + ε
      · exact ⟨x,List.mem_cons_self,h⟩
      have ta : tame J (fun i => -c i) := by
        intro i hi;obtain ⟨l,r⟩ := tc i hi;constructor <;> linarith
      have p := progress (x:=x) hz ta d small (by rw [dot_neg,dot_neg];linarith)
      obtain ⟨y,my,cost⟩ := ih (x:=push δ (fun i => -c i) x) (by linarith only [p,close])
      exact ⟨y,List.mem_cons_of_mem _ my,cost⟩
    · rename_i r eq
      have hr := List.mem_of_find?_eq_some eq
      have lt := List.find?_some eq
      rw [test,decide_eq_true_eq] at lt
      have ter := ok r hr
      have p := progress (x:=x) hz (tameR r hr) d small (by linarith)
      exact ih (by linarith only [close,p])

end DD.LLP
