import BOne.GaussTrio
import BOne.CirclePrice
import BOne.PlanarMetric

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Tilt
open Gauss Planar Filter Real Set

/-! Supplementary angles of a weighted planar equilibrium,
allowing collinear configurations. -/
def interior (a b c : ℝ) := arccos (Circle.cosine a b c)
def opposite (x : ℝ) := arccos (-x)

structure Triangle (a b c i j k : ℝ) : Prop where
  ha : a ∈ Icc (0:ℝ) π
  hb : b ∈ Icc (0:ℝ) π
  hc : c ∈ Icc (0:ℝ) π
  hi : 0 < i
  hj : 0 < j
  hk : 0 < k
  ea : j^2+k^2-i^2 = 2*j*k*cos a
  eb : k^2+i^2-j^2 = 2*k*i*cos b
  ec : i^2+j^2-k^2 = 2*i*j*cos c

variable {a b c i j k : ℝ}

theorem opp_range (x : ℝ) : opposite x ∈ Icc (0:ℝ) π :=
  ⟨arccos_nonneg _,arccos_le_pi _⟩

theorem interior_range (i j k : ℝ) : interior i j k ∈ Icc (0:ℝ) π :=
  ⟨arccos_nonneg _,arccos_le_pi _⟩

theorem opp_cos {x : ℝ} (hx : -1 ≤ x) (hy : x ≤ 1) : -cos (opposite x)=x := by
  rw [opposite,cos_arccos (by linarith) (by linarith),neg_neg]

theorem Triangle.cycle (d : Triangle a b c i j k) : Triangle b c a j k i :=
  ⟨d.hb,d.hc,d.ha,d.hj,d.hk,d.hi,d.eb,d.ec,d.ea⟩

theorem Triangle.turn (d : Triangle a b c i j k) : interior i j k=a := by
  have hj := d.hj
  have hk := d.hk
  rw [interior,Circle.cosine,d.ea,mul_div_cancel_left₀ _ (by positivity),
    arccos_cos d.ha.1 d.ha.2]

theorem Triangle.sines (d : Triangle a b c i j k) : j*sin a=i*sin b := by
  have hj := d.hj
  have hi := d.hi
  have hk := d.hk
  have eq : (2*k)^2 * (j*sin a)^2 = (2*k)^2 * (i*sin b)^2 := by
    calc
    _ = 4*k^2*j^2-(2*j*k*cos a)^2 := by
      rw [mul_pow j,sin_sq]
      ring
    _ = 4*k^2*i^2-(2*k*i*cos b)^2 := by rw [←d.ea,←d.eb];ring
    _ = _ := by rw [mul_pow i,sin_sq];ring
  exact (sq_eq_sq₀ (mul_nonneg hj.le (sin_nonneg_of_mem_Icc d.ha))
    (mul_nonneg hi.le (sin_nonneg_of_mem_Icc d.hb))).mp (mul_left_cancel₀ (by positivity) eq)

theorem Triangle.le_pair (d : Triangle a b c i j k) : a+b ≤ π := by
  have hi := d.hi
  have hj := d.hj
  have hk := d.hk
  have le : 0 ≤ k^2-(i-j)^2 := by
    have h := cos_le_one c
    linarith only [d.ec,mul_le_mul_of_nonneg_left h (show 0 ≤ 2*i*j by positivity)]
  have h : 0 ≤ cos a+cos b := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 2*i*j*k by positivity)
    calc
      0 ≤ (i+j)*(k^2-(i-j)^2) := mul_nonneg (by positivity) le
      _ = i*(j^2+k^2-i^2)+j*(k^2+i^2-j^2) := by ring
      _ = _ := by rw [d.ea,d.eb];ring
  have h' := arccos_le_arccos (show -cos b ≤ cos a by linarith)
  rw [arccos_cos d.ha.1 d.ha.2,arccos_neg,arccos_cos d.hb.1 d.hb.2] at h'
  linarith

theorem Triangle.sum (d : Triangle a b c i j k) : a+b+c=π := by
  have hi := d.hi
  have hj := d.hj
  have hk := d.hk
  have e : cos (a+b) = -cos c := by
    rw [cos_add]
    apply mul_left_cancel₀ (show 4*i*j*k^2 ≠ 0 by positivity)
    calc
      _ = (2*j*k*cos a)*(2*k*i*cos b)-4*k^2*(j*sin a)*(i*sin b) := by ring
      _ = (2*j*k*cos a)*(2*k*i*cos b)-4*k^2*(j*sin a)^2 := by rw [d.sines,pow_two (i*sin b),mul_assoc (4*k^2)]
      _ = (2*j*k*cos a)*(2*k*i*cos b)-4*k^2*j^2+(2*j*k*cos a)^2 := by
        rw [mul_pow j,sin_sq];ring
      _ = (-2*k^2)*(i^2+j^2-k^2) := by rw [←d.ea,←d.eb];ring
      _ = _ := by rw [d.ec];ring
  have h := congrArg arccos e
  rw [arccos_cos (add_nonneg d.ha.1 d.hb.1) d.le_pair,
    arccos_neg,arccos_cos d.hc.1 d.hc.2] at h
  linarith

end BOne.Tilt
