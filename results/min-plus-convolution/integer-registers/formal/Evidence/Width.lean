import Evidence.Spectrum
namespace Evidence.Band
open RealT4 RealT4.AP

theorem box_sum {n b : ℕ} {f : ℕ → ℤ}
    (h : ∀ i < n, (f i).natAbs ≤ b) :
    (∑ i ∈ Finset.range n, f i).natAbs ≤ n*b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.succ_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (Nat.lt_succ_self n)))

def capacity (s r x y q : ℕ) := x*(y*(q*(s*(s*(r*r)))))

theorem digit_bound {s D : ℕ} {r : ℕ → ℕ} {M : Matrix}
    {X : List Left} {Y : List Right} {Z : List Query} {R : ℕ}
    (hb : ∀ i < s, ∀ j < s, (M i j).natAbs ≤ R)
    (hr : ∀ z ∈ Z, r z.1 < s) (e : ℕ) :
    (digit s D r M X Y Z e).natAbs ≤ capacity s R X.length Y.length Z.length := by
  unfold digit capacity
  apply total_abs; intro x _
  apply total_abs; intro y _
  apply total_abs; intro z hz
  split
  next he =>
    have hx := (of_decide_eq_true he).1
    apply box_sum; intro a ha
    apply box_sum; intro b hbb
    unfold Lane.atom
    split
    · rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (hb _ ha _ hx) (hb _ (hr _ hz) _ hbb)
    · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- b is the amplitude exponent, one additional digit bit is used for bias.
It is computed directly from bit counts, without constructing the matrix. -/
def width (u d : ℕ) := (2*d+10)*(u+3)

theorem width_ok {u s d x y q p : ℕ}
    (hx : x ≤ 2^u) (hy : y ≤ 2^u) (hq : q ≤ 2^u)
    (hs : s ≤ 2^(u+2)) (hp : p ≤ 2^(u+2)) :
    capacity s ((2*p)^d) x y q < 2^width u d := by
  have hr : (2*p)^d ≤ 2^((u+3)*d) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by rw [pow_succ]; omega) _
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul hx (Nat.mul_le_mul hy (Nat.mul_le_mul hq
    (Nat.mul_le_mul hs (Nat.mul_le_mul hs (Nat.mul_le_mul hr hr))))))
  simp only [← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  unfold width; nlinarith

end Evidence.Band
