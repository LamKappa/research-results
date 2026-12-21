import Word3.Preparation
import Word3.Overhead

/-! Matrix initialization fits a linear allowance, including all
conditional comparisons. The tape and rank header remain live. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Prepare
open Ram Rank.Deploy Probe.Axes
variable {κ p m k n w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}

private theorem succ_rate {i r z : ℕ} (h : r ≤ z^i) (hz : 2 ≤ z) : r+1 ≤ z^(i+1) :=
  increase hz h (Nat.one_le_pow _ _ (by omega))

namespace Data
variable (u : Data T w)

def z := Scale.root m k (Scale.outer m k u.n)

theorem fitted : Scale.Fits (Scale.unit m k) u.n u.z := Scale.large_fit T.cfg u.large
theorem grid : Grid p m u.copies u.z := grid_of_settings T.cfg u.large

theorem small_power (u : Data T w) {i : ℕ} (hi : i ≤ Scale.reserve-1) : u.z^i ≤ u.n :=
  (Nat.pow_le_pow_right u.grid.pos hi).trans u.fitted.large

theorem matrix_size : u.cells ≤ u.z^3 := by
  have hg := u.grid
  have a : u.copies ≤ u.z :=
    (Nat.le_mul_of_pos_left _ T.cfg.mpos).trans hg.floor_size.le
  have b : u.bits ≤ u.z^2 := (Nat.le_succ _).trans hg.ell_bound
  exact Budget.norm (times (one a) b) (by decide)

theorem matrix_linear : u.cells ≤ u.n := u.matrix_size.trans (u.small_power (by decide))

theorem amount : per p m k u.n ≤ u.z^2763205 := by
  have h₁ := u.grid.ell_pow
  exact Budget.norm (times u.matrix_size (succ_rate h₁ u.grid.large)) (by decide)

theorem price (clock : ℕ) :
    charge u.n (per p m k u.n) clock ≤ (2*Scale.factor clock)*u.n := by
  have h : per p m k u.n ≤ 1*u.z^2763205 := by rw [one_mul];exact u.amount
  have he := u.fitted.charge h clock
  exact he.trans (Nat.mul_le_mul_left _ (u.small_power (by decide)))

theorem area : u.endAt ≤ (160+rankOrder)*(u.n+2) := by
  have h := u.ok.lengthA
  have g := u.ok.lengthB
  have t := u.ok.lengthC
  have f := u.matrix_linear
  have b := u.small
  unfold endAt whereAt matrix output reps Rank.Raw.total
  rw [add_mul]
  have : rankOrder ≤ rankOrder*(u.n+2) := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem local_matrix {y : Store} (h : Word3.Schedule.Stored y u.whereAt
    (candidate T.block u.copies)) :
    Word3.Schedule.Stored (Relocate.view u.base y) (matrix rankOrder u.n u.inst)
      (candidate T.block u.copies) := by
  intro i j
  unfold Relocate.view
  rw [←add_assoc,←add_assoc]
  exact h i j

end Data

end Word3.Prepare
