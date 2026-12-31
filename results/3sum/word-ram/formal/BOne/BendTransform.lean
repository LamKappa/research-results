import BOne.BendDerivative
import BOne.ArcTangent

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Bend
open Filter Set Real Gauss MeasureTheory

/-! The change of variable is established by differentiating
the sector primitive. This permits an endpoint at T=0. -/
variable {d p q k t T U a b x y ε : ℝ}

theorem arc_cost (d p q : ℝ) (ht : 0 < t) :
    HasDerivAt (fun u => -π*sector d (p+q) (p-q) (arc u)) (term d p q t) t := by
  have h := (hasDerivAt_arctan t).const_mul 2
  have hc : HasDerivAt arc (2*(1/(1+t^2))) t := h
  have hv := ((angle_slope d (p+q) (p-q) (arc_range ht)).comp t hc).const_mul (-π)
  convert! hv using 1
  rw [term,integrand,arc_rad ht]
  field_simp

theorem arc_area (d q k : ℝ) (hp : 0 < p) (ht : Span T) :
    area initial (d,p,q,k) T = -π*sector d (p+q) (p-q) (arc T) := by
  have hc : Continuous (fun u => -π*sector d (p+q) (p-q) (arc u)) :=
    continuous_const.mul ((Arc.sector_continuous ..).comp (by unfold arc;fun_prop))
  have hi := good_initial.int (v:=(d,p,q,k)) hp root ht
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hc.continuousOn
    (f':=term d p q) (fun t h => arc_cost d p q h.1) hi
  rw [show arc 0=0 by simp [arc],show sector d (p+q) (p-q) 0=0 by simp [sector],
    mul_zero,sub_zero] at he
  exact he

theorem sector_area (d q k : ℝ) (hp : 0 < p) (ha : a ∈ Icc (0:ℝ) (π/2)) :
    area initial (d,p,q,k) (tip a) = -π*sector d (p+q) (p-q) a := by
  rw [arc_area d q k hp (tip_range ha),arc_tip ha]

theorem strict_tip (ha : a ∈ Ioo (0:ℝ) (π/2)) (h1 : 0 < x+cos a*y)
    (h2 : 0 < y+cos a*x) : |(x-y)/2| * (tip a)^2 < (x+y)/2 := by
  have h : cos a = (1-(tip a)^2)/(1+(tip a)^2) :=
    by rw [←arc_cos (tip a),arc_tip (Ioo_subset_Icc_self ha)]
  rw [h] at h1 h2
  field_simp at h1 h2
  rw [←abs_of_nonneg (sq_nonneg (tip a)),←abs_mul]
  exact abs_lt.mpr ⟨by linarith only [h1],by linarith only [h2]⟩

theorem tip_cont (ha : a ∈ Ioo (0:ℝ) π) : ContinuousAt tip a := by
  have hs : cos (a/2) ≠ 0 := (cos_pos_of_mem_Ioo
    ⟨by linarith only [pi_pos,ha.1],by linarith only [ha.2]⟩).ne'
  unfold tip
  simp_rw [tan_eq_sin_div_cos]
  fun_prop (disch:=exact hs)

theorem tip_cont_closed (ha : a ∈ Icc (0:ℝ) (π/2)) : ContinuousAt tip a := by
  have hs : cos (a/2) ≠ 0 := (cos_pos_of_mem_Ioo
    ⟨by linarith only [pi_pos,ha.1],by linarith only [pi_pos,ha.2]⟩).ne'
  unfold tip
  simp_rw [tan_eq_sin_div_cos]
  fun_prop (disch:=exact hs)

end BOne.Bend
