import BOne.TiltSpin

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Tilt
open Gauss Planar Filter Real Set

variable {a b c i j k : ℝ}
variable {r s t ε C τ l m n a' b' c' : ℝ} {u v w : Plane}

theorem three_sq (l m n : ℝ) : (|l|+|m|+|n|)^2 ≤ 3*energy l m n := by
  unfold energy
  linarith only [sq_nonneg (|l|-|m|),sq_nonneg (|l|-|n|),sq_nonneg (|m|-|n|),
    sq_abs l,sq_abs m,sq_abs n]

theorem reverse_drift (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hs : i+j+k=1) (l m n : ℝ) :
    |drift i j k l m n-2*i*l| ≤ |l|+|m|+|n| := by
  rw [drift,show i*l+j*m+k*n-2*i*l= -(i*l)+j*m+k*n by ring]
  apply (abs_add_le ..).trans
  apply add_le_add
  · apply (abs_add_le ..).trans
    rw [abs_neg,abs_mul,abs_mul,abs_of_pos hi,abs_of_pos hj]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
      (mul_le_of_le_one_left (abs_nonneg _) (by linarith))
  rw [abs_mul,abs_of_pos hk]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)

theorem Close.variation (q : Close r s t a b c i j k ε C τ)
    (hn : drift r s t l m n ≤ 0) (hp : 0 ≤ drift i j k l m n) :
    |drift i j k l m n*(drift i j k l m n-2*i*l)| ≤
      allowance ε C τ * (3*energy l m n) := by
  rw [abs_mul,abs_of_nonneg hp]
  have h1 := q.perturb hn
  have h2 := reverse_drift q.tri.hi q.tri.hj q.tri.hk q.sum l m n
  have ha := q.allow
  apply (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans
  rw [mul_assoc,←pow_two]
  exact mul_le_mul_of_nonneg_left (three_sq ..) ha.le

theorem gram_difference (d : Triangle a b c i j k)
    (h : i • u+j • v+k • w=0)
    (hu : ‖u‖^2=1-l^2) (hv : ‖v‖^2=1-m^2) (hw : ‖w‖^2=1-n^2)
    (ha : ⟪Planar.join m v,Planar.join n w⟫= -cos a') :
    2*j*k*(cos a-cos a') = drift i j k l m n*(drift i j k l m n-2*i*l) := by
  have h1 := inner_scaled h
  rw [hu,hv,hw] at h1
  rw [pair_point] at ha
  unfold drift
  linarith only [d.ea,h1,congrArg (fun y => 2*j*k*y) ha]

theorem Close.error (q : Close r s t a b c i j k ε C τ)
    (hn : drift r s t l m n ≤ 0) (hp : 0 ≤ drift i j k l m n)
    (he : 2*j*k*(cos a-cos a') = drift i j k l m n*(drift i j k l m n-2*i*l))
    (ha : a' ∈ Icc (0:ℝ) π) :
    (2*π)⁻¹*|a-a'| ≤ ε*C*energy l m n/16 := by
  have h1 := q.variation hn hp
  have hj := q.tri.hj
  have hk := q.tri.hk
  have ht := q.ht
  have hm : τ^3 ≤ j*k*sin a := by
    rw [pow_succ,pow_two]
    exact mul_le_mul (mul_le_mul q.hj q.hk ht.le hj.le) q.ha ht.le (by positivity)
  rw [←he,abs_mul,abs_of_pos (show 0 < 2*j*k by positivity),allowance] at h1
  have h2 := mul_le_mul_of_nonneg_left (angle_cost q.tri.ha ha)
    (show 0 ≤ 2*j*k by positivity)
  have h3 := mul_le_mul_of_nonneg_right hm (show 0 ≤ (2*π)⁻¹*|a-a'| by positivity)
  have he' := mul_nonneg (mul_nonneg (mul_nonneg q.he.le q.hc.le) (pow_nonneg q.ht.le 3))
    (energy_nn l m n)
  apply le_of_mul_le_mul_left _ (pow_pos ht 3)
  linarith only [h1,h2,h3,he']

end BOne.Tilt
