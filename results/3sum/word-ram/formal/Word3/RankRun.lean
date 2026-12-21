import Word3.RankScan

/-! Iterate the actual selected rows. The estimates charge factors of eight
per chosen row. Every displayed inequality is integral, including the exact
threshold sufficient for the terminal C score to vanish. -/

namespace Word3.Rank
open Finset
variable {p d h l k n ell : ℕ} [hp : Fact p.Prime] {A E : Type}

theorem advance {x y b c m q : ℕ} (hs : y * q ≤ c * x) (hb : x * m ≤ b) :
    y * (m*q) ≤ c * b := by
  calc
    _ = y*q*m := by ring
    _ ≤ c*x*m := Nat.mul_le_mul_right _ hs
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hb

def initialC (n d k : ℕ) := n^(2*k+1)*d.choose (2*k)
def initialB (n d k : ℕ) := 3*n^k*d.choose k

namespace Data
variable [DecidableEq A]

structure AC (D : Data A p d) (P : Plan p d h l) (n k : ℕ) : Prop where
  a : D.collision P * p^(h+l) ≤ 8^(h+l)*(2*n^2)
  c : D.cert P k * p^(2*h*k+l*k) ≤ 8^(h+l)*p^h*initialC n d k

structure ABC (D : Data A p d) (P : Plan p d h l) (n k : ℕ) : Prop extends AC D P n k where
  b : D.bucket P k * p^((h+l)*k) ≤ 8^(h+l)*p^(h+l)*initialB n d k

variable {D : Data A p d} {P : Plan p d h l}

theorem start (hn : D.Sizes n) (k : ℕ) : D.ABC (Plan.empty p d) n k := by
  constructor
  · constructor
    · simpa using D.collision_bound (Plan.empty p d) hn
    · simpa [initialC] using D.cert_bound (Plan.empty p d) hn k
  · simpa [initialB] using D.bucket_bound (Plan.empty p d) hn k

theorem ABC.high (hP : D.ABC P n k) (hd : D.Valid) (hk : 0 < k) :
    D.ABC (D.highNext P k) n k := by
  obtain ⟨ha,hb,hc⟩ := high_pass P hd hk
  have ht : h+1+l = h+l+1 := by omega
  constructor
  · constructor
    · rw [ht,pow_succ p (h+l)]
      exact (advance ha hP.a).trans (by rw [pow_succ 8 (h+l)]; exact le_of_eq (by ring))
    · rw [show 2*(h+1)*k+l*k = 2*h*k+l*k+2*k by ring, pow_add, ht]
      exact (advance hc hP.c).trans (by
        rw [pow_succ 8 (h+l),pow_succ p h]; exact le_of_eq (by ring))
  · rw [ht,show (h+l+1)*k = (h+l)*k+k by ring,pow_add]
    exact (advance hb hP.b).trans (by
      rw [pow_succ 8 (h+l),pow_succ p (h+l)]; exact le_of_eq (by ring))

theorem AC.low (hP : D.AC P n k) {Q : Plan p d h (l+1)}
    (ha : D.collision Q * p ≤ 8 * 1 * D.collision P)
    (hc : D.cert Q k * p^k ≤ 8 * 1 * D.cert P k) : D.AC Q n k := by
  constructor
  · rw [← Nat.add_assoc,pow_succ p (h+l)]
    exact (advance ha hP.a).trans (by rw [pow_succ 8 (h+l)]; exact le_of_eq (by ring))
  · rw [show 2*h*k+(l+1)*k = (2*h*k+l*k)+k by ring, pow_add, ← Nat.add_assoc h l]
    exact (advance hc hP.c).trans (by rw [pow_succ 8 (h+l)]; exact le_of_eq (by ring))

theorem ABC.middle (hP : D.ABC P n k) (hd : D.Valid) (hk : 0 < k) :
    D.ABC (D.middleNext P k) n k := by
  obtain ⟨ha,hb,hc⟩ := middle_pass P hd hk
  refine ⟨hP.toAC.low ha hc,?_⟩
  rw [← Nat.add_assoc h l,show (h+l+1)*k = (h+l)*k+k by ring,pow_add]
  exact (advance hb hP.b).trans (by
    rw [pow_succ 8 (h+l),pow_succ p (h+l)]; exact le_of_eq (by ring))

def leading (D : Data A p d) (k : ℕ) : (h : ℕ) → Plan p d h 0
  | 0 => Plan.empty p d
  | j+1 => D.highNext (D.leading k j) k

def middle (D : Data A p d) (k h : ℕ) : (l : ℕ) → Plan p d h l
  | 0 => D.leading k h
  | j+1 => D.middleNext (D.middle k h j) k

def finish (D : Data A p d) (k h l : ℕ) (S : Returns E p d ell) :
    (t : ℕ) → Plan p d h (l+t) × Returns E p d ell
  | 0 => (D.middle k h l,S)
  | t+1 =>
    let prev := D.finish k h l S t
    D.tailNext prev.1 prev.2 k

theorem leading_bound (hd : D.Valid) (hn : D.Sizes n) (hk : 0 < k) (h : ℕ) :
    D.ABC (D.leading k h) n k := by
  induction h with
  | zero => exact start hn k
  | succ h ih => exact ih.high hd hk

theorem middle_bound (hd : D.Valid) (hn : D.Sizes n) (hk : 0 < k) (h l : ℕ) :
    D.ABC (D.middle k h l) n k := by
  induction l with
  | zero => exact leading_bound hd hn hk h
  | succ l ih => exact ih.middle hd hk

theorem finish_bound (hd : D.Valid) (hn : D.Sizes n) (hk : 0 < k) (h l : ℕ)
    {S : Returns E p d ell} (hs : S.Valid) (t : ℕ) :
    D.AC (D.finish k h l S t).1 n k ∧ (D.finish k h l S t).2.Valid ∧
    (D.finish k h l S t).2.total * p^t ≤ 8^t * S.total := by
  induction t with
  | zero =>
    rw [finish]
    exact ⟨(middle_bound hd hn hk h l).toAC,hs,by simp⟩
  | succ t ih =>
    obtain ⟨hP,hv,ht⟩ := ih
    obtain ⟨ha,hs',hc⟩ := tail_pass (D.finish k h l S t).1 hd hv hk
    rw [finish]
    refine ⟨hP.low ha hc,hv.step _,?_⟩
    rw [pow_succ p t]
    exact (advance hs' ht).trans (by rw [pow_succ 8 t]; exact le_of_eq (by ring))

theorem AC.zero (hP : D.AC P n k)
    (hsmall : 8^(h+l)*p^h*initialC n d k < p^(2*h*k+l*k)) : D.cert P k = 0 := by
  by_contra! hc
  have hge := Nat.mul_le_mul_right (p^(2*h*k+l*k)) (Nat.one_le_iff_ne_zero.mpr hc)
  rw [one_mul] at hge
  exact Nat.not_lt_of_ge (hge.trans hP.c) hsmall

end Data
end Word3.Rank
