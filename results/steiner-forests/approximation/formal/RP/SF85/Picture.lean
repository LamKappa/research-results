import RP.SF85.Density
namespace R85.Net
noncomputable section
open Finset
open scoped Classical
variable {ι : Type} [DecidableEq ι] {Z A S J K : Finset ι} {i j : ι}
    {y b : ι → ℚ} {levels sub bottom : Finset ℚ} {t u c δ γ : ℚ}


/-- Constants for a single comparison, independent of the number of layers.
The hidden drawing has cap M, inflation D and lifetime bounded by N waves. -/
structure Gauge where
  M : ℚ
  D : ℚ
  N : ℕ
  dist : 0 < M
  stretch : 1 ≤ D
  count : 1 ≤ (N:ℚ)*prec

namespace Gauge
variable (a : Gauge)

def walk := factor a.D * a.M
def cloud := inflation a.walk a.M a.N
def force := powerLoad a.walk a.N
def lift := (a.walk+prec)*a.N
def contact := a.lift+a.M+a.lift
def tick := a.D*a.contact
def radius := a.lift + a.N*a.tick
def outer := a.radius + a.cloud
def guard := a.lift+(a.outer+a.D*(2*a.outer))
def zone := a.guard+a.cloud
def spread := 2*a.zone
def danger := a.force*(40*a.D^2*a.zone + 20*a.M)
def density := a.force*(a.D*(2*a.outer)+2*a.M)
def error := a.danger+8*a.radius

theorem D_pos : 0 < a.D := zero_lt_one.trans_le a.stretch
theorem N_pos : 0 < a.N :=
  Nat.pos_of_ne_zero (by intro h;have := a.count;rw [h] at this;norm_num at this)
theorem N_one : (1:ℚ) ≤ a.N := by exact_mod_cast a.N_pos
theorem walk_pos : 0 < a.walk := mul_pos (factor_pos a.stretch) a.dist
theorem cloud_nn : 0 ≤ a.cloud := inflation_nn a.walk_pos.le a.dist.le _
theorem force_nn : 0 ≤ a.force := powload_nn a.walk_pos.le _
theorem lift_pos : 0 < a.lift :=
  mul_pos (add_pos a.walk_pos prec_pos) (Nat.cast_pos.mpr a.N_pos)
theorem contact_pos : 0 < a.contact := add_pos (add_pos a.lift_pos a.dist) a.lift_pos
theorem tick_pos : 0 < a.tick := mul_pos a.D_pos a.contact_pos
theorem radius_pos : 0 < a.radius :=
  add_pos a.lift_pos (mul_pos (Nat.cast_pos.mpr a.N_pos) a.tick_pos)
theorem outer_pos : 0 < a.outer := add_pos_of_pos_of_nonneg a.radius_pos a.cloud_nn
theorem guard_pos : 0 < a.guard :=
  add_pos a.lift_pos (add_pos a.outer_pos (mul_pos a.D_pos (by have := a.outer_pos;positivity)))
theorem zone_pos : 0 < a.zone := add_pos_of_pos_of_nonneg a.guard_pos a.cloud_nn
theorem spread_pos : 0 < a.spread := mul_pos (by norm_num) a.zone_pos
theorem danger_nn : 0 ≤ a.danger := by
  unfold danger
  have := a.force_nn;have := a.zone_pos;have := a.dist
  positivity
theorem density_nn : 0 ≤ a.density := by
  unfold density
  have := a.force_nn;have := a.outer_pos;have := a.dist;have := a.D_pos
  positivity
theorem error_pos : 0 < a.error :=
  add_pos_of_nonneg_of_pos a.danger_nn (mul_pos (by norm_num) a.radius_pos)

theorem tick_big : a.contact ≤ a.tick := le_mul_of_one_le_left a.contact_pos.le a.stretch
theorem wide : a.tick ≤ a.outer := by
  have h := le_mul_of_one_le_left a.tick_pos.le a.N_one
  exact h.trans ((le_add_of_nonneg_left a.lift_pos.le).trans (le_add_of_nonneg_right a.cloud_nn))
theorem wide_left : a.lift+a.tick ≤ a.guard := by
  apply add_le_add le_rfl
  exact a.wide.trans (le_add_of_nonneg_right (mul_nonneg a.D_pos.le
    (mul_nonneg (by norm_num) a.outer_pos.le)))
theorem outside : a.outer ≤ a.zone := by
  unfold zone guard
  linarith only [a.lift_pos,a.cloud_nn,mul_pos a.D_pos a.outer_pos]
theorem safe : a.contact ≤ a.spread :=
  a.tick_big.trans (a.wide.trans (a.outside.trans (by unfold spread;linarith only [a.zone_pos])))
end Gauge

end
end R85.Net

