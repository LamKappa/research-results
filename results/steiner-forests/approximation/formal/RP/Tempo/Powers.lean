import RP.Tempo.TreeList
namespace Tempo.Bin
open Cell
def rank (a : ℕ) := a.bits.length

theorem rank_iff (a k : ℕ) : rank a ≤ k ↔ a < 2^k := by
  induction a using Nat.binaryRec' generalizing k with
  | zero => simp [rank]
  | bit b a h ih =>
    unfold rank
    rw [Nat.bits_append_bit a b h,List.length_cons]
    cases k with
    | zero =>
      have hn := (Nat.bit_ne_zero_iff (b:=b) (n:=a)).mpr h
      rw [pow_zero]
      omega
    | succ k =>
      rw [Nat.bit_lt_two_pow_succ_iff,Nat.succ_le_succ_iff]
      exact ih _

theorem power (a : ℕ) : a < 2^rank a := (rank_iff ..).mp le_rfl

theorem rank_zero : rank 0=0 := by simp [rank]
theorem rank_mono {a b : ℕ} (h : a ≤ b) : rank a ≤ rank b :=
  (rank_iff ..).mpr (lt_of_le_of_lt h (power _))

theorem rank_log (a : ℕ) : rank a ≤ 1 + a.log2 := by
  rw [rank_iff,add_comm]
  by_cases h : a=0
  · simp [h]
  exact (Nat.log2_lt h).mp (Nat.lt_add_one _)
theorem rank_le (a : ℕ) : rank a ≤ a := (rank_iff ..).mpr Nat.lt_two_pow_self

theorem rank_mul (a b : ℕ) : rank (a*b) ≤ rank a + rank b := by
  rw [rank_iff,pow_add]
  exact (Nat.mul_le_mul_right _ (power a).le).trans_lt
    (Nat.mul_lt_mul_of_pos_left (power b) (by positivity))

theorem rank_add (a b : ℕ) : rank (a+b) ≤ rank a + rank b + 1 := by
  rw [rank_iff,pow_succ]
  have ha := (power a).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ (rank b)))
  have hb := (power b).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left (rank b) (rank a)))
  omega

theorem digitSize (b : Bool) : length b ≤ 1 := by cases b <;> decide

theorem number_size (n : ℕ) :
    rank n ≤ length n ∧ length n ≤ 2*rank n := by
  have h := account (l:=n.bits) (n:=1) fun b _ => digitSize b
  rw [Nat.mul_comm] at h
  exact ⟨count n.bits,h⟩

def decode (l : List Bool) := l.foldr Nat.bit 0
theorem decode_bits (a : ℕ) : decode a.bits=a := by
  induction a using Nat.binaryRec' with
  | zero => simp [decode]
  | bit b a h ih =>
    rw [Nat.bits_append_bit _ _ h]
    exact congrArg (Nat.bit b) ih

theorem bit_prec (q : Bool) (n : ℕ) : rank (Nat.bit q n) ≤ rank n+1 := by
  rw [rank_iff,Nat.bit_lt_two_pow_succ_iff]
  exact power _

theorem bits_empty (n : ℕ) : n.bits=[] ↔ n=0 := by
  refine ⟨fun he => ?_,by rintro rfl;exact Nat.zero_bits⟩
  rw [← decode_bits n,he]
  rfl

theorem fitDigits (l : List Bool) : rank (decode l) ≤ l.length := by
  induction l with
  | nil => exact rank_zero.le
  | cons a l ih => exact (bit_prec a (decode l)).trans (Nat.succ_le_succ ih)

end Tempo.Bin
