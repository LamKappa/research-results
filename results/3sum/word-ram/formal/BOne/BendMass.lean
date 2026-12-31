import BOne.BendAngle

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Bend
open Filter Set Real Gauss MeasureTheory

/-! Uniform bounds at the singular endpoint t=0. The density
factor and the factor multiplied by its logarithmic slope have the
same integrable majorant, also at reciprocal dimension zero. -/
variable {d p q k t T U a b x y ε : ℝ}

def H (d p q t : ℝ) := density (trim d) (rad p q t)
def M (d p q t : ℝ) := Gauss.slope (trim d) (rad p q t)
def Z (d p q t : ℝ) := H d p q t / t^2

theorem rad_floor (ht : 0 < t) (p q : ℝ) : p^2/t^2 ≤ rad p q t := by
  exact le_trans (le_add_of_nonneg_right (sq_nonneg q))
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (sq_nonneg t)))

theorem rad_pos (hp : 0 < p) (ht : 0 < t) (q : ℝ) : 0 < rad p q t :=
  (show 0 < p^2/t^2 by positivity).trans_le (rad_floor ht ..)

theorem Hpos (d p q t : ℝ) : 0 < H d p q t :=
  density_pos (in_trim d).1 (rad_nn ..)

theorem Zpos (hp : 0 < t) (d p q : ℝ) : 0 < Z d p q t :=
  div_pos (Hpos ..) (by positivity)
theorem Znn (d p q t : ℝ) : 0 ≤ Z d p q t := div_nonneg (Hpos ..).le (sq_nonneg _)

theorem Mnn (d p q t : ℝ) : 0 ≤ M d p q t := by
  have hw := (in_trim d).1
  have := rad_nn p q t
  unfold M Gauss.slope
  positivity

theorem Mpos (hp : 0 < p) (ht : 0 < t) (d q : ℝ) : 0 < M d p q t := by
  have hw := (in_trim d).1
  have hx := rad_pos hp ht q
  unfold M Gauss.slope
  positivity

theorem first_cap (hd : d ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) :
    density d x*x ≤ 4 := by
  have h := radial_decay hd hx
  have h0 := hd.1
  have hr := radial_pos h0 hx
  calc
    _ ≤ ((1+d)*radial d x)*x :=
      mul_le_mul_of_nonneg_right (div_le_self (by positivity)
        (le_add_of_nonneg_right (mul_nonneg h0 hx))) hx
    _ ≤ (2*(1+x/2)⁻¹)*x := by gcongr;linarith only [hd.2]
    _ ≤ 4 := by field_simp;linarith

theorem second_cap (hd : d ∈ Icc (0:ℝ) 1) (hx : 0 ≤ x) :
    density d x*Gauss.slope d x*x ≤ 128 := by
  have h := radial_two hd.1 hx
  have h0 := hd.1
  have hr := radial_pos h0 hx
  calc
    _ = (1+d)*(1+3*d)*(radial d x/(1+d*x)^2)*x^2 := by
      unfold density Gauss.slope
      field_simp
    _ ≤ 2*4*((1+x/4)^2)⁻¹*x^2 := by
      have h1 : 1+d ≤ 2 := by linarith only [hd.2]
      have h2 : 1+3*d ≤ 4 := by linarith only [hd.2]
      gcongr
    _ ≤ 128 := by field_simp;nlinarith

theorem Zbound (hp : 0 < p) (ht : 0 < t) (d q : ℝ) : Z d p q t ≤ 4/p^2 := by
  rw [le_div_iff₀ (by positivity),Z]
  calc
    _ = H d p q t * (p^2/t^2) := by ring
    _ ≤ H d p q t * rad p q t := mul_le_mul_of_nonneg_left (rad_floor ht ..) (Hpos ..).le
    _ ≤ 4 := first_cap (in_trim _) (rad_nn ..)

theorem ZMbound (hp : 0 < p) (ht : 0 < t) (d q : ℝ) :
    Z d p q t * M d p q t ≤ 128/p^2 := by
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = H d p q t * M d p q t * (p^2/t^2) := by rw [Z]; ring
    _ ≤ H d p q t * M d p q t * rad p q t := mul_le_mul_of_nonneg_left (rad_floor ht ..)
      (mul_nonneg (Hpos ..).le (Mnn ..))
    _ ≤ 128 := second_cap (in_trim _) (rad_nn ..)

end BOne.Bend
