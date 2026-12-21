import Word3.RankProjection
import Word3.RankSigned

/-! Signed digit vectors and carry bits in a sequential base conversion. -/

namespace Word3.Rank.Raw
open Word3.Carry Word3.Cell
variable {d p b m : ℕ} [hp : Fact p.Prime]

def bits : {d : ℕ} → Pattern d → ℕ
  | 0, _ => 0
  | d+1, q => (q 0).toNat + 2 * bits (d := d) (Fin.tail q)

def bit (c i : ℕ) := c / 2^i % 2
def previous (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => bit c i

theorem bit_bound (c i : ℕ) : bit c i ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
theorem previous_bound (c i : ℕ) : previous c i ≤ 1 := by
  cases i
  · exact Nat.zero_le _
  · exact bit_bound _ _

theorem bits_size (q : Pattern d) : bits q < 2^d := by
  induction d with
  | zero => simp [bits]
  | succ d ih =>
    have h := ih (Fin.tail q)
    rw [bits,pow_succ]
    cases q 0 <;> simp [Bool.toNat] <;> omega

theorem bits_bit (q : Pattern d) (i : ℕ) : bit (bits q) i = atPos q (i+1) := by
  induction d generalizing i with
  | zero => simp [bits,bit,atPos]
  | succ d ih =>
    have h : (q 0).toNat < 2 := by cases q 0 <;> decide
    cases i with
    | zero =>
      rw [bit,bits,pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
      simp [atPos]
    | succ i =>
      rw [bit,bits,pow_succ',← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide : 0 < 2),Nat.div_eq_of_lt h,Nat.zero_add]
      rw [← bit,ih]
      by_cases hi : i < d
      · simp [atPos,hi,Fin.tail]
      · simp [atPos,hi]

theorem bits_previous (q : Pattern d) (i : ℕ) : previous (bits q) i = atPos q i := by
  cases i with
  | zero => rfl
  | succ i => exact bits_bit q i

def stepInt (b x c i : ℕ) : ℤ :=
  ↑(digit b x i) + ↑b * ↑(bit c i) - ↑(previous c i)

def rawVector (p D b x c : ℕ) : Dig p D := fun i => ↑(stepInt b x c i.val)

theorem source_vector (a : ℤ) :
    rawVector p (d+1) b (shifted m a) 0 = reduce p (src d b m a) := by
  funext i
  have h : previous 0 i.val = 0 := by cases i.val <;> simp [previous,bit]
  simp [rawVector,stepInt,reduce,src,h,bit]

omit hp in
theorem target_vector (c : ℤ) (q : Pattern d) :
    rawVector p (d+1) b (shifted (2*m) c) (bits q) = reduce p (tgt b m c q) := by
  funext i
  simp only [rawVector,stepInt,reduce,tgt,bits_bit,bits_previous]

theorem residue (b x c i : ℕ) :
    stepInt b x c i % ↑p = ↑(stepInt b x c i : ZMod p).val := (ZMod.val_intCast _).symm

end Word3.Rank.Raw
