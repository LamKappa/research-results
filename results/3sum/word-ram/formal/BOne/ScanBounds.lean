import BOne.DigitBudget
import Word3.RankNested

/-! Limits for the work outside the dense engine. They refer to the
concrete chosen projection and include paths with collisions. -/
set_option autoImplicit false
set_option maxHeartbeats 460000
namespace BOne.Size
open Seven Word3 Word3.Rank Word3.Carry Word3.Grouped Word3.Labels Word3.Accounting
variable {p m s q n κ w d k B : ℕ}
namespace Fits
variable (h : Fits p m s q n)
include h

theorem axis_bounds {a : ℕ} (ha : 1 ≤ a) (hb : a ≤ 1000000000) :
    level p m s^(a-1) ≤ p^(a*m*s) ∧ p^(a*m*s) ≤ level p m s^a := by
  have e := repeated_range (m:=m) (s:=s) h.prime.one_lt ha (hb.trans h.width)
  rw [level,←pow_mul,←pow_mul,Nat.mul_comm _ (a-1),Nat.mul_comm _ a]
  exact e

theorem projection_width :
    level p m s^(unit+siteBits-2) ≤ p^(high m s+(middle m s+rest m s)) := by
  rw [←Nat.add_assoc,prefix_length,pow_add]
  have he := h.axis_bounds (a:=siteBits) (by decide) (by decide)
  exact (show level p m s ^ (unit+siteBits-2) =
    level p m s^(unit-1)*level p m s^(siteBits-1) by rw [←pow_add];rfl).trans_le
      (Nat.mul_le_mul h.digits_range.1 he.1)

theorem deletion_work {l : ℕ}
    (hl : l * p^(high m s + (middle m s+rest m s)) ≤
      8^(high m s + (middle m s+rest m s)) * (2*n^2)) :
    n*l ≤ level p m s ^ (memBits+4) := by
  let z := level p m s
  have h₂ : 2 ≤ z := h.level_gt
  have hn := h.lower_grid
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=unit+siteBits-2)
    (Nat.zero_lt_of_lt h.level_gt))
  rw [mul_assoc n]
  calc
    _ ≤ n * (l*p^(high m s + (middle m s+rest m s))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.projection_width)
    _ ≤ z^unit * (z*(z*(z^unit)^2)) :=
      Nat.mul_le_mul hn (hl.trans (Nat.mul_le_mul h.front_tax
        (Nat.mul_le_mul h₂ (Nat.pow_le_pow_left hn 2))))
    _ = _ := by
      change z^unit * (z*(z*(z^unit)^2)) = z^(memBits+4)*z^(unit+siteBits-2)
      rw [←pow_add,←pow_mul,←pow_succ',←pow_succ',←pow_add]
      rfl

theorem witness_work :
    n * p^(middle m s+rest m s) ≤ level p m s ^ (unit+2*siteBits) := by
  have he := h.axis_bounds (a:=siteBits) (by decide) (by decide)
  rw [pow_add,pow_add, two_mul,pow_add]
  exact Nat.mul_le_mul h.lower_grid (Nat.mul_le_mul he.2 he.2)

end Fits

namespace Input
variable {x : Instance} [Fact p.Prime] (h : Input x p m s q n k B κ d w)
include h

theorem collision_scans (c : Pattern d) :
    let T := selectedTags p x B (n^κ) k (high m s) (middle m s) (rest m s) (empty p d) c
    n * (losses (keys x.A) T.left + losses (keys x.B) T.right) ≤
      level p m s ^ (memBits+4) := h.size.deletion_work (h.deleted c)

theorem low_scans :
    n * Fintype.card (Dig p (middle m s+rest m s)) ≤
      level p m s ^ (unit+2*siteBits) := by
  rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  exact h.size.witness_work

end Input
end BOne.Size
