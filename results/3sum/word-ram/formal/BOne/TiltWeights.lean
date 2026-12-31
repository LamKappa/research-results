import BOne.TiltAngles

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 850000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Tilt
open Gauss Planar Filter Real Set

variable {a b c i j k : ℝ}
variable {u v w : Plane}

theorem unit_len {V : Type} [NormedAddCommGroup V] {u : V}
    (h : ‖u‖^2=1) : ‖u‖=1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (h.trans (one_pow _).symm)

theorem opp_inner {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {x y : V}
    (hx : ‖x‖=1) (hy : ‖y‖=1) : ⟪x,y⟫= -cos (opposite ⟪x,y⟫) := by
  have h := abs_real_inner_le_norm x y
  rw [hx,hy,mul_one] at h
  exact (opp_cos (abs_le.mp h).1 (abs_le.mp h).2).symm

theorem rotate (d : i • u+j • v+k • w=0) : j • v+k • w+i • u=0 := by
  rw [add_comm _ (i • u),←add_assoc,d]

theorem weighted (d : i • u+j • v+k • w=0)
    (hu : ‖u‖^2=1) (hv : ‖v‖^2=1) (hw : ‖w‖^2=1) :
    j^2+k^2-i^2=2*j*k*cos (opposite ⟪v,w⟫) := by
  have h := inner_scaled d
  rw [hu,hv,hw,opp_inner (unit_len hv) (unit_len hw)] at h
  linarith only [h]

theorem from_vectors (d : i • u+j • v+k • w=0)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hu : ‖u‖^2=1) (hv : ‖v‖^2=1) (hw : ‖w‖^2=1) :
    Triangle (interior i j k) (interior j k i) (interior k i j) i j k ∧
    Diagram u v w (interior i j k) (interior j k i) (interior k i j) := by
  have h : Triangle (opposite ⟪v,w⟫) (opposite ⟪w,u⟫) (opposite ⟪u,v⟫) i j k :=
    ⟨opp_range _,opp_range _,opp_range _,hi,hj,hk,weighted d hu hv hw,
      weighted (rotate d) hv hw hu,weighted (rotate (rotate d)) hw hu hv⟩
  rw [h.turn,h.cycle.turn,h.cycle.cycle.turn]
  exact ⟨h,unit_len hu,unit_len hv,unit_len hw,opp_inner (unit_len hv) (unit_len hw),
      opp_inner (unit_len hw) (unit_len hu),opp_inner (unit_len hu) (unit_len hv)⟩

def share (a b c : ℝ) := sin a/(sin a+sin b+sin c)

theorem Triangle.share (d : Triangle a b c i j k) (e : i+j+k=1)
    (h : 0 < a) (h' : a < π) : Tilt.share a b c=i := by
  have ha := sin_pos_of_pos_of_lt_pi h h'
  have hb := sin_nonneg_of_mem_Icc d.hb
  have hc := sin_nonneg_of_mem_Icc d.hc
  rw [Tilt.share,div_eq_iff (by positivity)]
  linarith only [d.sines,d.cycle.cycle.sines,congrArg (· * sin a) e]

theorem perimeter (h : a+b+c=π) : sin a*sin a+sin b*sin b-sin c*sin c =
    2*sin a*sin b*cos c := by
  rw [show c=π-(a+b) by linarith,sin_pi_sub,cos_pi_sub,sin_add,cos_add]
  linear_combination -sin b^2 * sin_sq_add_cos_sq a - sin a^2 * sin_sq_add_cos_sq b

theorem share_trial (ha : a ∈ Ioo (0:ℝ) π) (hb : b ∈ Ioo (0:ℝ) π)
    (hc : c ∈ Ioo (0:ℝ) π) (e : a+b+c=π) :
    Triangle a b c (share a b c) (share b c a) (share c a b) ∧
      share a b c + share b c a + share c a b=1 := by
  let D := sin a+sin b+sin c
  have h1 := sin_pos_of_pos_of_lt_pi ha.1 ha.2
  have h2 := sin_pos_of_pos_of_lt_pi hb.1 hb.2
  have h3 := sin_pos_of_pos_of_lt_pi hc.1 hc.2
  have hd : 0 < D := by unfold D;positivity
  rw [share,share,share,show sin b+sin c+sin a=D by unfold D;ring,
    show sin c+sin a+sin b=D by unfold D;ring]
  change Triangle a b c (sin a/D) (sin b/D) (sin c/D) ∧ sin a/D+sin b/D+sin c/D=1
  refine ⟨⟨Ioo_subset_Icc_self ha,Ioo_subset_Icc_self hb,Ioo_subset_Icc_self hc,
    by positivity,by positivity,by positivity,?_,?_,?_⟩,?_⟩
  · field_simp
    linarith only [perimeter (a:=b) (b:=c) (c:=a) (by linarith)]
  · field_simp
    linarith only [perimeter (a:=c) (b:=a) (c:=b) (by linarith)]
  · field_simp
    linarith only [perimeter e]
  rw [←add_div,←add_div]
  exact div_self hd.ne'

end BOne.Tilt
