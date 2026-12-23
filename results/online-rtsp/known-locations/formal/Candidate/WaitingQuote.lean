import Candidate.UniformTail
namespace OnlineRTSP.Listing
open Deterministic
variable {R b H r W p h X w q E B S : Rat}

variable {P Y M K a U t k : Rat} {i j : Nat} {flag : Bool}


def pivot : Rat := 297/1000
def askWait (j : Nat) (p h X : Rat) (f : Bool) :=
  guarantee j pivot (if f then h+pivot-p else 0) X

def nextCredit (b H R : Rat) := max 0 (H+pivot*R-b)
def promise (j : Nat) (R b H r : Rat) :=
  if j=6 then commitment 6 R b H r else target R b H r

theorem slope_positive (nn : 0 ≤ p) (i : Nat) : 0 ≤ (row i).price*p :=
  Rat.mul_nonneg (coefficient i).1 nn

theorem guarantee_more (i : Nat) (nn : 0 ≤ p) (le : h ≤ H) (X : Rat) :
    guarantee i p h X ≤ guarantee i p H X :=
  Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left le (slope_positive nn i))

theorem pivot_div (pos : 0<R) : pivot*R/R=pivot := Rat.mul_div_cancel (Rat.ne_of_gt pos)

theorem wait_time (c : Current R b H r W) (legal : pivot < b/R) :
    0 ≤ pivot*R ∧ pivot*R ≤ b ∧ pivot*R ≤ R/2 ∧ 0 ≤ nextCredit b H R ∧
    ¬pivot < pivot*R/R := by
  have u := c.context
  have fee := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt legal) (Rat.le_of_lt u.pos)
  rw [u.weight] at fee
  have z := u.pos
  rw [pivot_div u.pos];unfold nextCredit;unfold pivot at fee ⊢;grind

theorem rate_shift (c : Current R b H r W) (flag : Bool) :
    (if flag then H/R+pivot-b/R else 0) ≤ nextCredit b H R/R := by
  have t := c.context
  apply Rat.le_of_mul_le_mul_right _ t.pos
  rw [Rat.div_mul_cancel (Rat.ne_of_gt t.pos)]
  have := t.prev;have := t.weight
  unfold nextCredit
  split <;> grind

theorem wait_commit (c : Current R b H r W) (j0 : j ≤ 6) (flag : Bool) :
    R*askWait j (b/R) (H/R) (r/R) flag ≤
      promise j R (pivot*R) (nextCredit b H R) r := by
  have a := c.context.pos
  have b0 := guarantee_more j (by decide +kernel : 0 ≤ pivot) (rate_shift c flag) (r/R)
  have u : R*askWait j (b/R) (H/R) (r/R) flag ≤
      commitment j R (pivot*R) (nextCredit b H R) r := by
    unfold commitment
    rw [pivot_div a]
    exact Rat.mul_le_mul_of_nonneg_left b0 (Rat.le_of_lt a)
  rw [promise];split
  · rename_i h;rw [←h];exact u
  · exact Rat.le_trans u (target_ge _ (by omega) a _ _ _)

end OnlineRTSP.Listing
