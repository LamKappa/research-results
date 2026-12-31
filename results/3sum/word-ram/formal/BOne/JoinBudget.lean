import BOne.VisitPrice
import BOne.CountKeys

/-! All tested rows, including rejected choices, have a short-word
worst-case budget when the front population has the proved size.
Expansion uses a separate bound on the matches actually emitted. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Join
open Word3 Word3.Ram BOne.Seven BOne.Size BOne.Arrays BOne.Emitter BOne.Screen Finset
variable {p m J b n : ℕ} [hp : Fact p.Prime] (T : Certificate p m J b)

variable {M : ℕ} (R : Task T n M)
variable (D : Seven.Data p m n) (P : Certificate.Dye p m n)
    (d : ShiftWord p m J n) (t : Tag p m n)


def probes := (chosen T.book (T.Active n) D P).card * Fintype.card (GridSite p m n)
def assignments (n : ℕ) :=
  2*((∑ d ∈ T.Active n, (T.pane d).missing) * Fintype.card (PairSite p m n) *
      (depth p m n+1))

theorem allocation (big : 400000000 ≤ digits p) (hm : 0 < m) (hn : 0 < n) :
    assignments T n ≤ level p m n^timeBits := by
  have z : 0 < level p m n := Nat.pow_pos (by decide : 0 < 2)
  have a := mul_bound (T.free n) (site_cap p m n)
  have w : 2*(depth p m n+1) ≤ level p m n :=
    (Nat.mul_le_mul_right _ (by decide : 2 ≤ 128)).trans (depth_bound big hm hn)
  unfold assignments
  rw [Nat.mul_left_comm]
  exact (Nat.mul_le_mul (a.trans_eq (Plan.budget_eq ..)) w).trans
    ((pow_succ ..).symm.le.trans (Nat.pow_le_pow_right z
      (by decide : maskBits+4+unit+1 ≤ timeBits)))

theorem bound (big : 400000000 ≤ digits p) (hm : 0 < m) (hn : 0 < n)
    (large : 100 ≤ level p m n)
    (y : probes T D P ≤ level p m n ^ timeBits)
    (e : extraCost T R D P ≤ level p m n ^ timeBits) :
    totalCost T R D P ≤ level p m n^(timeBits+1) := by
  have z : 0 < level p m n := Nat.pow_pos (by decide : 0 < 2)
  have g : Fintype.card (ShiftWord p m J n) ≤ level p m n ^ timeBits := by
    have t : Fintype.card (ShiftWord p m J n) = ambient p m J n := by
      unfold ShiftWord ambient
      rw [Fintype.card_fun,Fintype.card_fin]
    rw [t]
    exact (ambient_bound T n).trans (Nat.pow_le_pow_right z (by decide : shiftBits+1 ≤ timeBits))
  have a := allocation T big hm hn
  have v : ∑ d ∈ T.Active n, (T.pane d).views ≤ level p m n^timeBits :=
    (T.visible _).trans ((Plan.budget_eq p m n _).le.trans
      (Nat.pow_le_pow_right z (by decide : viewBits+3 ≤ timeBits)))
  have q := fewer_tags T n
  rw [visit_price]
  unfold assignments at a
  unfold probes at y
  apply le_trans _ ((Nat.mul_le_mul_right (level p m n^timeBits) large).trans_eq (pow_succ' ..).symm)
  omega

theorem count_price (big : 400000000 ≤ digits p) (hm : 0 < m) (hn : 0 < n)
    (large : 100 ≤ level p m n) (y : probes T D P ≤ level p m n^timeBits) :
    totalCost T (countTask T D P) D P ≤ level p m n^(timeBits+1) :=
  bound T _ D P big hm hn large y ((extra_count T D P).le.trans y)

end BOne.Join
