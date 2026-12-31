import BOne.BendGrowth

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Bend
open Filter Set Real Gauss MeasureTheory

/-! Add a boundary derivative and a centered moment to the
Hessian. Their correction has a controlled integral. -/
variable {d p q k t T U a b x y ε : ℝ} {r m s : ℝ}
variable (w : Window p q T U)

def tilt (r m T s₀ : ℝ) := 1 - addend r m * s₀ + step r m T

theorem scalar_bound (h : Range r m T) (hs : 0 < s) (ht : t ∈ Ioo (0:ℝ) T)
    {s₀ : ℝ} (hc : 0 ≤ (s-s₀)*(m-t^2)) :
    tilt r m T s₀ * (t^2-m) <
      (t^2+r^2*m^2) - cost r m s t +
        step r m T*(growth r s t*(T-t)^2-(T^2-t^2)) := by
  have he : step r m T * (T^2-m)=m*(1+r^2*m) :=
    div_mul_cancel₀ _ (sub_pos.mpr h.limit).ne'
  unfold tilt
  linarith only [h.cost hs ht.1 ht.2 hc,he]

theorem step_pos (h : Range r m T) : 0 < step r m T :=
  div_pos (mul_pos h.hm (add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (sq_nonneg _) h.hm.le))) (sub_pos.mpr h.limit)

theorem second_eq (hp : 0 < p) (d q m t : ℝ) :
    second d p q (q*m/p) t =
    Z d p q t * (t^2+(aspect p q)^2*m^2 -
      cost (aspect p q) m (M d p q t) t) := by
  rw [second,cost_signed hp,tangent_sq,cost]
  ring

def correction (d p q m T : ℝ) :=
  tilt (aspect p q) m T (M d p q (√m))

include w in
theorem Window.pointwise (d : ℝ) (hm : 0 < m) (hu : m < T^2)
    (ht : t ∈ Ioo (0:ℝ) T) :
    correction d p q m T * (Z d p q t*t^2 - m*Z d p q t) <
      second d p q (q*m/p) t + step (aspect p q) m T * wallSlope d p q T t := by
  have h := scalar_bound (w.range hm hu) (Mpos w.hp ht.1 d q) ht (w.cov d hm hu ht)
  rw [second_eq w.hp,wallSlope,speed,correction]
  linarith only [mul_lt_mul_of_pos_left h (Zpos ht.1 d p q)]

theorem wall_start (d q T : ℝ) (hp : 0 < p) :
    ContinuousWithinAt (wall d p q T) (Icc 0 T) 0 := by
  let g := fun t : ℝ => (T-t)^2*t*(4/p^2)
  have hv : Continuous g := by unfold g;fun_prop
  have h : Tendsto g (𝓝[Icc 0 T] 0) (𝓝 0) := by
    have h1 := (hv.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Icc 0 T))
    rwa [show g 0=0 by simp [g]] at h1
  rw [ContinuousWithinAt,wall_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht using wall_nonneg _ _ _ _ ht.1
  filter_upwards [self_mem_nhdsWithin] with t ht
  rcases ht.1.eq_or_lt with he|he
  · rw [←he,wall_zero];simp [g]
  have h1 := mul_le_mul_of_nonneg_left (Zbound hp he d q)
    (show 0 ≤ (T-t)^2*t by positivity)
  apply le_trans _ h1
  rw [wall,Z]
  exact le_of_eq (by field_simp)

theorem wall_cont (d q T : ℝ) (hp : 0 < p) :
    ContinuousOn (wall d p q T) (Icc 0 T) := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl|h
  · exact wall_start d q T hp
  exact (wall_derivative d q T hp h).continuousAt.continuousWithinAt

end BOne.Bend
