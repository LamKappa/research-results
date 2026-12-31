import BOne.Contract
import Word3.OriginalRows
import Word3.RateReading
import Word3.Wrap

/-!
Transfer of an actual large-input execution to the public B1 resource
contract. The time argument is the number of instruction steps. The
dispatcher, the cold start, and the externally charged padded I/O are
included in the conclusion. This file does not supply the fast branch.
-/
set_option autoImplicit false
set_option exponentiation.threshold 200000
namespace BOne
open Word3 Word3.Ram

abbrev CPow (n z a b c : ℕ) := z ^ b ≤ c * (n+2)^a

theorem Meets.read {code : Code} {κ w d C : ℕ} (ok : Meets code κ w d C) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧
    ∀ n (x : Instance), Admissible x n κ w →
      ∃ out s t, Completion code n d x out s t ∧ x.Rows out ∧
        limit n d ≤ 2^(((n+2).log2+1)*d) ∧
        (0 < n → (total n s t : ℝ) ≤ A * (n:ℝ)^((18158:ℝ)/10000) ∧
                  (s:ℝ) ≤ B * (n:ℝ)^((162883:ℝ)/100000)) := by
  refine ⟨factor C 18158 10000,factor C 162883 100000,factor_pos ..,factor_pos ..,?_⟩
  intro n x hx
  obtain ⟨out,s,t,r,ht,hs⟩ := ok n x hx
  refine ⟨out,s,t,r,r.correct.rows,word_width _ _,?_⟩
  intro hn
  have time := power_read ht (by decide) hn
  have space := power_read hs (by decide) hn
  rw [Nat.cast_ofNat,Nat.cast_ofNat] at time space
  exact ⟨time,space⟩

/-- A size witness is only used in the analysis and is never an input.
It can depend on the input size. The fast program gets no advice. -/
structure Fast (fast : Code) (κ w d u L T S r i j : ℕ) : Prop where
  run : ∀ n, u ≤ n → ∀ x, Admissible x n κ w →
    ∃ z s t out, 1 < z ∧ n ≤ z^r ∧ z^r ≤ L*n ∧ 2 ≤ s ∧ s ≤ limit n d ∧
      Run (x.tape n) (inputWords n) s (limit n d) fast zero out t ∧
      4*x.c ≤ s ∧ x.Answers out ∧ t ≤ T*z^i ∧ s ≤ S*z^j

namespace Fast
open Word3.Entry

variable {fast : Code} {κ w d u L T S r i j : ℕ}

theorem pay {n z t s : ℕ} (hz : 1 < z) (hn : n ≤ z^r)
    (ri : r ≤ i) (ji : j ≤ i) (ht : t ≤ T*z^i) (hs : s ≤ S*z^j) :
    total n s (t+88) ≤ (T+16*S+320)*z^i := by
  have hn' := hn.trans (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hz) ri)
  have hs' := hs.trans (Nat.mul_le_mul_left S (Nat.pow_le_pow_right
    (Nat.zero_lt_of_lt hz) ji))
  have h1 := Nat.pow_pos (Nat.zero_lt_of_lt hz) (n := i)
  unfold total inputWords
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 16]
  omega

theorem transfer {n z t a b : ℕ} (hz : 1 < z) (hn : z^r ≤ L*n)
    (ht : t ≤ T*z^i) (rate : i*b ≤ r*a) :
    CPow n t a b (T^b*L^a) := by
  calc
    t^b ≤ (T*z^i)^b := Nat.pow_le_pow_left ht _
    _ = T^b*z^(i*b) := by rw [mul_pow,pow_mul]
    _ ≤ T^b*z^(r*a) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hz) rate)
    _ ≤ T^b*(L*n)^a := by rw [pow_mul z r]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
    _ ≤ (T^b*L^a)*(n+2)^a := by
      rw [mul_pow,←mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

private theorem bounded {a b j k n : ℕ} (hab : a ≤ b) {C : ℕ} (hc : b^j ≤ C) :
    a^j ≤ C*(n+2)^k := (Nat.pow_le_pow_left hab _).trans (hc.trans
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))))

private theorem join (a b c d : ℕ) :
    a ≤ a+b+c+d+1 ∧ b ≤ a+b+c+d+1 ∧ c ≤ a+b+c+d+1 ∧ d ≤ a+b+c+d+1 := by omega

theorem wrap (hf : Fast fast κ w d u L T S r i j)
    (ri : r ≤ i) (ji : j ≤ i)
    (clock : i*10000 ≤ r*18158) (peak : j*100000 ≤ r*162883) :
    ∃ d' C, 0 < d' ∧ 0 < C ∧ Meets (program u fast) κ w d' C := by
  let C₁ := (T+16*S+320)^10000 * L^18158
  let C₂ := S^100000 * L^162883
  let C₃ := (shortTime u)^10000
  let C₄ := (Direct.directWords u)^100000
  let C := C₁+C₂+C₃+C₄+1
  obtain ⟨h₁,h₂,h₃,h₄⟩ := join C₁ C₂ C₃ C₄
  refine ⟨coeff κ w d u fast, C, by unfold coeff degree; omega, Nat.succ_pos _,?_⟩
  intro n x hx
  by_cases hu : u ≤ n
  · obtain ⟨z,s,t,out,hz,hn,hr,hs,hw,run,alloc,ans,ht,hS⟩ := hf.run n hu x hx
    have hm := mono n (by unfold coeff;omega : d ≤ coeff κ w d u fast)
    refine ⟨out,s,t+88,complete hx hs (hw.trans hm) ?_ alloc ans,?_,?_⟩
    · rw [ite_eq_left hu]; exact run.raise_cap hm
    · exact raise (transfer hz hr (pay hz hn ri ji ht hS) clock) h₁
    · exact raise (transfer hz hr hS peak) h₂
  · obtain ⟨out,s,t,rc,ht,hs⟩ := short hx (by omega : n < u) d fast
    exact ⟨out,s,t,rc,bounded ht h₃,bounded hs h₄⟩

end Fast
end BOne
