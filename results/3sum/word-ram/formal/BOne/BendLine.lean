import BOne.BendMass

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Bend
open Filter Set Real Gauss MeasureTheory

/-! Derivatives along (p−k h,q+h). We use a factor of π in
the objective, absorbing the Gaussian angular normalization. -/
variable {d p q k t T U a b x y ε : ℝ}

def term (d p q t : ℝ) := -kernel d (rad p q t)/(1+t^2)
def drift (p q k t : ℝ) := q*t^2-k*p
def first (d p q k t : ℝ) := Z d p q t * drift p q k t
def second (d p q k t : ℝ) :=
  Z d p q t * (t^2+k^2) -
  Z d p q t * M d p q t * (drift p q k t ^2 / (p^2+q^2*t^2))

theorem term_eq (d p q t : ℝ) :
    term d p q t = -radial (trim d) (rad p q t)/(1+t^2) := by
  rw [term,kernel,max_eq_right (rad_nn ..)]

theorem kernel_H (d p q t : ℝ) :
    H d p q t = (1+trim d)*kernel d (rad p q t)/(1+trim d*rad p q t) := by
  rw [H,density,kernel,max_eq_right (rad_nn ..)]

theorem drift_bound (hp : 0 < p) (q k t : ℝ) :
    drift p q k t ^2 / (p^2+q^2*t^2) ≤ t^2+k^2 := by
  rw [div_le_iff₀ (by positivity),drift]
  linarith only [sq_nonneg (t*(q*k+p))]

theorem rad_diff (p q k t h : ℝ) (ht : 0 < t) :
    HasDerivAt (fun x => rad (p-k*x) (q+x) t)
      (2*(1+t^2)/t^2*drift (p-k*h) (q+h) k t) h := by
  have h1 := (hasDerivAt_id' h).const_mul k
  have h2 := (((((h1.const_sub p).pow 2).div_const (t^2))).add
    (((hasDerivAt_id' h).const_add q).pow 2)).const_mul (1+t^2)
  convert! h2 using 1
  simp only [drift]
  field_simp
  ring

theorem term_diff (d p q k t h : ℝ) (ht : 0 < t) :
    HasDerivAt (fun x => term d (p-k*x) (q+x) t) (first d (p-k*h) (q+h) k t) h := by
  simp only [term_eq]
  have e := (((diff (in_trim d).1 (rad_nn (p-k*h) (q+h) t)).comp h
    (rad_diff p q k t h ht)).neg).div_const (1+t^2)
  convert! e using 1
  rw [first,Z,H]
  field_simp

theorem mass_diff (d p q k t h : ℝ) (ht : 0 < t) :
    HasDerivAt (fun x => H d (p-k*x) (q+x) t)
      (-(1+3*trim d)*H d (p-k*h) (q+h) t/(2*(1+trim d*rad (p-k*h) (q+h) t)) *
        (2*(1+t^2)/t^2*drift (p-k*h) (q+h) k t)) h :=
  (density_deriv (in_trim d).1 (rad_nn (p-k*h) (q+h) t)).comp h (rad_diff p q k t h ht)

theorem first_diff (d p q k t h : ℝ) (ht : 0 < t) (hp : 0 < p-k*h) :
    HasDerivAt (fun x => first d (p-k*x) (q+x) k t) (second d (p-k*h) (q+h) k t) h := by
  have h1 := (hasDerivAt_id' h).const_mul k
  have h2 : HasDerivAt (fun x => drift (p-k*x) (q+x) k t) (t^2+k^2) h := by
    convert! (((hasDerivAt_id' h).const_add q).mul_const (t^2)).sub
      ((h1.const_sub p).const_mul k) using 1
    ring
  have h3 := ((mass_diff d p q k t h ht).div_const (t^2)).mul h2
  convert! h3 using 1
  unfold second Z M Gauss.slope
  have he : rad (p-k*h) (q+h) t = (1+t^2)/t^2*((p-k*h)^2+(q+h)^2*t^2) := by
    rw [rad];field_simp
  rw [he]
  have hd := (in_trim d).1
  have hh : 0 < (p-k*h)^2+(q+h)^2*t^2 := by positivity
  field_simp
  ring

end BOne.Bend
