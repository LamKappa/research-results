import RealT4.PhysicalAP

/-!
Grading uniform programs. h is an explicit public binary length. The word cap
is 2^((h+1)k). A run with volume v is allowed (v+1)·2^((⌊√h⌋+1)k) steps.
k is part of the implementation, picked before any input. Only the exponent is
kept by this proof layer. The emitted Code consists of ordinary instructions.
-/
namespace RealT4.Circuit

def rootLen (h : ℕ) := h.sqrt+1
def words (h k : ℕ) := 2^((h+1)*k)
def slow (h k : ℕ) := 2^(rootLen h*k)
def bill (h v k : ℕ) := (v+1)*slow h k

variable {h k m n t v a b : ℕ}

@[simp] theorem words_zero (h : ℕ) : words h 0 = 1 := by simp [words]
@[simp] theorem slow_zero (h : ℕ) : slow h 0 = 1 := by simp [slow]

theorem words_add (h a b : ℕ) : words h (a+b) = words h a * words h b := by
  simp [words,Nat.mul_add,pow_add]
theorem slow_add (h a b : ℕ) : slow h (a+b) = slow h a * slow h b := by
  simp [slow,Nat.mul_add,pow_add]
theorem bill_add (h v a b : ℕ) : bill h v (a+b) = bill h v a * slow h b := by
  rw [bill,bill,slow_add,mul_assoc]

theorem words_pow (h k a : ℕ) : words h k ^ a = words h (k*a) := by
  rw [words,words,← pow_mul,Nat.mul_assoc]
theorem slow_pow (h k a : ℕ) : slow h k ^ a = slow h (k*a) := by
  rw [slow,slow,← pow_mul,Nat.mul_assoc]

theorem words_mono (h : ℕ) (e : a ≤ b) : words h a ≤ words h b :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ e)
theorem slow_mono (h : ℕ) (e : a ≤ b) : slow h a ≤ slow h b :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ e)
theorem bill_mono (h v : ℕ) (e : a ≤ b) : bill h v a ≤ bill h v b :=
  Nat.mul_le_mul_left _ (slow_mono _ e)
theorem bill_vol (h k : ℕ) (e : a ≤ b) : bill h a k ≤ bill h b k :=
  Nat.mul_le_mul_right _ (Nat.succ_le_succ e)

theorem slow_lt (h k : ℕ) : k < slow h k :=
  (Nat.lt_two_pow_self (n:=k)).trans_le (Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos h.sqrt)))
theorem slow_words (h k : ℕ) : slow h k ≤ words h k :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.sqrt_le_self _)))
theorem words_lt (h k : ℕ) : k < words h k := (slow_lt _ _).trans_le (slow_words _ _)
theorem slow_bill (h v k : ℕ) : slow h k ≤ bill h v k :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos v)
theorem bill_lt (h v k : ℕ) : k < bill h v k := (slow_lt _ _).trans_le (slow_bill _ _ _)
theorem vol_bill (h v k : ℕ) : v+1 ≤ bill h v k :=
  Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt (slow_lt h k))

theorem h_word (h : ℕ) : h+1 ≤ words h 1 := by
  rw [words,mul_one]; exact Nat.lt_two_pow_self.le
theorem h_slow (h : ℕ) : h+1 ≤ slow h 2 := by
  have ha : h < rootLen h * rootLen h := Nat.lt_succ_sqrt h
  have hb : rootLen h ≤ slow h 1 := by
    rw [slow,mul_one]; exact Nat.lt_two_pow_self.le
  exact ha.trans_le ((Nat.mul_le_mul hb hb).trans_eq (slow_add h 1 1).symm)

theorem slow_double (h a : ℕ) : slow h a + slow h a ≤ slow h (a+1) := by
  rw [slow_add,← Nat.mul_two]
  exact Nat.mul_le_mul_left _ (slow_lt h 1)
theorem words_double (h a : ℕ) : words h a + words h a ≤ words h (a+1) := by
  rw [words_add,← Nat.mul_two]
  exact Nat.mul_le_mul_left _ (words_lt h 1)
theorem bill_double (h v a : ℕ) : bill h v a + bill h v a ≤ bill h v (a+1) := by
  rw [bill_add,← Nat.mul_two]
  exact Nat.mul_le_mul_left _ (slow_lt h 1)

theorem w_sum (ha : m ≤ words h a) (hb : n ≤ words h b) :
    m+n ≤ words h (a+b+1) :=
  (Nat.add_le_add (ha.trans (words_mono _ (Nat.le_add_right _ _)))
    (hb.trans (words_mono _ (Nat.le_add_left _ _)))).trans (words_double _ _)
theorem s_sum (ha : m ≤ slow h a) (hb : n ≤ slow h b) :
    m+n ≤ slow h (a+b+1) :=
  (Nat.add_le_add (ha.trans (slow_mono _ (Nat.le_add_right _ _)))
    (hb.trans (slow_mono _ (Nat.le_add_left _ _)))).trans (slow_double _ _)
theorem b_sum (ha : m ≤ bill h v a) (hb : n ≤ bill h v b) :
    m+n ≤ bill h v (a+b+1) :=
  (Nat.add_le_add (ha.trans (bill_mono _ _ (Nat.le_add_right _ _)))
    (hb.trans (bill_mono _ _ (Nat.le_add_left _ _)))).trans (bill_double _ _ _)

theorem w_mul (ha : m ≤ words h a) (hb : n ≤ words h b) :
    m*n ≤ words h (a+b) := (Nat.mul_le_mul ha hb).trans_eq (words_add _ _ _).symm
theorem s_mul (ha : m ≤ slow h a) (hb : n ≤ slow h b) :
    m*n ≤ slow h (a+b) := (Nat.mul_le_mul ha hb).trans_eq (slow_add _ _ _).symm
theorem b_mul (ha : m ≤ bill h v a) (hb : n ≤ slow h b) :
    m*n ≤ bill h v (a+b) := (Nat.mul_le_mul ha hb).trans_eq (bill_add _ _ _ _).symm

theorem b_more (h v a b c : ℕ) :
    bill h v a + bill h v b + c ≤ bill h v (a+b+c+2) := by
  have e := b_sum (b_sum (le_refl (bill h v a)) (le_refl (bill h v b))) (bill_lt h v c).le
  exact e.trans (bill_mono _ _ (by omega))

theorem w_more (h a b c : ℕ) : words h a + words h b + c ≤ words h (a+b+c+2) := by
  have e := w_sum (w_sum (le_refl (words h a)) (le_refl (words h b))) (words_lt h c).le
  exact e.trans (words_mono _ (by omega))

/-- Changing the polynomial-scale public word bound only costs a constant factor
in the exponent of slow. -/
theorem slack_of_word (h k : ℕ) {n : ℕ} (hn : n ≤ words h k) :
    slack n ≤ slow h (k+2) := by
  have hd : n.log2 ≤ (h+1)*k := by
    have hi := (bits_mono hn)
    have he : bits (words h k) ≤ (h+1)*k+1 :=
      (Nat.log2_lt (show words h k ≠ 0 by unfold words; positivity)).mpr
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    unfold bits at hi he; omega
  have h₀ : h < rootLen h * rootLen h := Nat.lt_succ_sqrt h
  have hr : 1 ≤ rootLen h := Nat.succ_pos _
  have h₃ : (h+1)*k ≤ (rootLen h * (k+1))*(rootLen h*(k+1)) := by
    have hk : k ≤ (k+1)*(k+1) := by nlinarith
    exact (Nat.mul_le_mul h₀ hk).trans_eq (by ring)
  have hl : n.log2.sqrt ≤ rootLen h * (k+1) :=
    (Nat.sqrt_le_sqrt (hd.trans h₃)).trans (by rw [Nat.sqrt_eq])
  apply Nat.pow_le_pow_right (by decide : 0<2)
  unfold root
  rw [show k+2=k+1+1 from rfl, Nat.mul_succ]
  omega

end RealT4.Circuit
