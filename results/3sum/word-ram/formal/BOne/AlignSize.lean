import BOne.LayerCost
import BOne.GridCost

/-! Match the actual row counts and the chosen two-level prefix
schedule to the capacity statements used for the paper bounds. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8800
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Size.Plan
open Word3 Word3.Ram BOne.Seven BOne.Arrays
variable {κ p m J b : ℕ} [hp : Fact p.Prime] {T : Parameters κ p m J b} (A : Plan T)

abbrev baseRank := (Certificate.radix p m J)^A.dense.power
def depthLevel (n : ℕ) := level p m (A.depth n)

theorem base_pos : 0 < A.baseRank := Nat.pow_pos (volume_pos ..)

omit hp in
theorem budget_eq (p m s q : ℕ) :
    volume q (length p m*s) = level p m s ^ q := by
  rw [volume,level,←pow_mul,Nat.mul_comm q]

theorem frequencies (p m : ℕ) [Fact p.Prime] :
    Fintype.card (C p m) ≤ Fintype.card (Fr p m) := by
  simp only [C,Fr,Binary.Dg,Fintype.card_fun,Fintype.card_fin,ZMod.card]
  exact Nat.pow_le_pow_left (Transform.width_lt p).1 _

theorem in_size (n : ℕ) :
    Fintype.card (Fin A.dense.power → Layer.X (H p m) (E p m) (U p m) J) ^
      (A.lead n + A.back n) = XCount p m (A.depth n) := by
  simp only [Layer.X,XCount,depth,Certificate.Tables.depth,
    Fintype.card_fun,Fintype.card_fin,←pow_mul]
  rw [mul_assoc,Nat.mul_comm A.dense.power]
  symm
  exact (Fintype.card_congr (Numbering.vectors (Fintype.equivFin _) _)).trans (Fintype.card_fin _)

omit hp in
theorem fr_size (s : ℕ) :
    Fintype.card (Fr p m) ^ s = FCount p m s := by
  symm
  exact (Fintype.card_congr (Numbering.vectors (Fintype.equivFin (Fr p m)) s)).trans (Fintype.card_fin _)

theorem out_size (s : ℕ) :
    Emitter.card p m s = QueryCount p m s := by
  unfold Emitter.card Emitter.arity QueryCount Emitter.Digit
  rw [Fintype.card_fun,Fintype.card_fin]

theorem shapes (n : ℕ) : (J+1)^A.depth n ≤ A.depthLevel n := by
  have a : J+1 ≤ 2^length p m := by
    have := T.design.slack.flag
    omega
  exact (Nat.pow_le_pow_left a _).trans_eq (pow_mul ..).symm

theorem short_fits (n : ℕ) :
    Fintype.card (Fin A.dense.power → Layer.X (H p m) (E p m) (U p m) J) ^
      (A.lead n + A.back n) ≤ A.baseRank ^ A.back n := by
  rw [A.in_size]
  exact (A.main_capacity n).2.2.2.2

end BOne.Size.Plan
