import Evidence.FastLevel

namespace Evidence.Fast
open Net

def halfLog (d : ℕ) := (d+1)/2
def child (d : ℕ) := halfLog d+2
def order (d : ℕ) := halfLog d+1

theorem child_lt {d : ℕ} (hd : ¬ d ≤ 8) : child d < d := by
  unfold child halfLog
  omega

/-- A length 2^d ordinary product with zero padding at the final output.
Each recursive call is on a cyclic vector of twice the transform length. -/
def kernel (p : ℕ) (d : ℕ) : Family p (2^d) :=
  if hd : d ≤ 8 then direct p (2^d)
  else level (2^d) (order d) (2^halfLog d) (kernel p (child d))
termination_by d
decreasing_by exact child_lt hd

variable {p d : ℕ}

theorem two_ne [Fact p.Prime] (hp : p%2=1) : (2:ZMod p) ≠ 0 := by
  have h : (2:ℕ) < p := by have := (Fact.out : p.Prime).two_le; omega
  intro e
  have h₀ : ((2:ℕ):ZMod p)=0 := by simpa using e
  have dv := (ZMod.natCast_eq_zero_iff _ _).mp h₀
  exact (Nat.not_le_of_gt h) (Nat.le_of_dvd (by decide) dv)

theorem kernel_ok [Fact p.Prime] (hp : p%2=1) (d : ℕ) :
    Correct (kernel p d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rw [kernel]
    split
    · exact direct_ok p _
    · rename_i hd
      apply level_ok (two_ne hp) (ih (child d) (child_lt hd))
      · change 2^(order d+1)=2^order d+2^order d
        rw [pow_succ,Nat.mul_two]
      · rw [order,pow_succ,Nat.mul_comm]
      · rw [← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        unfold halfLog; omega

def weight (d : ℕ) := 32768*(d+1)^16
def budget (d : ℕ) := 2^d * weight d
def height (d : ℕ) := 1024*(d+1)

theorem reduce_weight (hd : ¬ d ≤ 8) :
    16 * (weight (child d) + (33*order d+38)) + 14 ≤ weight d := by
  have e : 5*(child d+1) ≤ 4*(d+1) := by unfold child halfLog; omega
  have a := Nat.pow_le_pow_left e 16
  rw [mul_pow,mul_pow] at a
  have c : 32*(child d+1)^16 ≤ (d+1)^16 := by
    have le : 32*4^16 ≤ (5:ℕ)^16 := by decide
    have h := Nat.mul_le_mul_right ((child d+1)^16) le
    rw [Nat.mul_comm 32, Nat.mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left (h.trans a) (by decide)
  have u : d+1 ≤ (d+1)^16 := by
    simpa using Nat.pow_le_pow_right (show 0 < d+1 by omega) (show 1≤16 by decide)
  have g : order d ≤ d := by unfold order halfLog; omega
  unfold weight
  omega

theorem kernel_price (p d : ℕ) (y : Vec p (2^d)) :
    Price (kernel p d y) (budget d) (height d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rw [kernel]
    split
    · rename_i hd
      have klein : 2^d ≤ 256 := Nat.pow_le_pow_right (by decide) hd
      have ub : 32768 ≤ weight d := Nat.le_mul_of_pos_right _ (by positivity)
      constructor
      · simp only [direct,count,Fintype.card_fin,budget]
        calc
          _ = 2^d * (6*2^d+2) := by ring
          _ ≤ 2^d * weight d := Nat.mul_le_mul_left _ (by omega)
      · change 2^d+1 ≤ 1024*(d+1)
        omega
    · rename_i hd
      apply (level_price (d:=order d) (b:=2^halfLog d)
        (ih (child d) (child_lt hd)) y).relax
      · have a : 2^order d * 2^child d ≤ 2^d * 16 := by
          rw [← pow_add,show 16 = (2:ℕ)^4 by decide,← pow_add]
          apply Nat.pow_le_pow_right (by decide)
          unfold order child halfLog; omega
        unfold budget
        calc
          _ = (2^order d * 2^child d) * (weight (child d)+(33*order d+38)) + 14*2^d :=
            by ring
          _ ≤ (2^d*16) * (weight (child d)+(33*order d+38)) + 14*2^d :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ a) _
          _ = 2^d * (16*(weight (child d)+(33*order d+38))+14) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (reduce_weight hd)
      · unfold order height child halfLog
        omega

end Evidence.Fast
