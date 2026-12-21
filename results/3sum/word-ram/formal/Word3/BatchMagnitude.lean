import Word3.BatchSizes

/-! Bound every initial value independently of the correction phase. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 210000
namespace Word3.DenseJob
open Orbit Probe Probe.Axes Ram ReadTable Word3.Stream.Rates
open scoped Classical
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
  {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}

theorem mass_bound {α S F D Y : Type} (a : Finset α) (t : α → Entry S F D Y)
    (f : α → ℤ) {n w : ℕ} (ha : a.card ≤ n) (hf : ∀ z ∈ a, (f z).natAbs ≤ n^w)
    (s : S) (b : F) (d : D) (y : Y) :
    (mass a t f s b d y).natAbs ≤ n^(w+1) := by
  rw [pow_succ']
  apply le_trans _ (Nat.mul_le_mul_right _ ha)
  apply Word3.Zero.sum_bound
  intro i hi
  split
  · exact hf _ hi
  · exact Nat.zero_le _

namespace Task
variable (x : Task T w)

theorem value_bound (u : x.Chunk) (h a q s) :
    (x.answer u h a q s).natAbs ≤ (x.n+2)^(2*w+16) := by
  unfold answer Panel.signalAt
  rw [ReadTable.eval_eq]
  apply le_trans _ (Nat.pow_le_pow_right (by omega : 0 < x.n+2)
    (by omega : 2*w+9 ≤ 2*w+16))
  apply Offers.signal_bound _ _ _ _ x.leaf_small x.full_small x.band_small x.tail_small
    x.part_small
  · intro h a d y
    unfold Post.leftBank
    exact mass_bound x.data.left x.data.x x.fa (x.lengthA.trans (Nat.le_add_right ..))
      x.leftSize _ _ _ _
  · intro a i d y
    unfold Post.rightBank rightTable
    split
    · exact mass_bound x.data.right x.data.y x.fb (x.lengthB.trans (Nat.le_add_right ..))
        x.rightSize _ _ _ _
    · exact Nat.zero_le _

end Task
end Word3.DenseJob
