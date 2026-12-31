import BOne.CircleTrial
import BOne.AxisDerivative

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 770000
open scoped Classical Topology
namespace BOne.Circle
open Filter Set Real
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Radial Word3
variable {X K : Type} [MetricSpace X] [Field K] {T : ConeData X}
  {a b c m r s t : ℝ}
theorem cosine_eval (hm : 0 < m) (h : Legal m a b c) :
    cosine (sin a) (sin b) (sin c) = cos a := by
  rw [cosine,h.law,mul_div_cancel_left₀ _
    (mul_ne_zero (mul_ne_zero (by norm_num) (hm.trans_le h.y.margin).ne')
      (hm.trans_le h.z.margin).ne')]

theorem trial_eq (hm : 0 < m) (h : Legal m a b c) (r s t : ℝ) :
    trial (sin a) (sin b) (sin c) r s t = P a b c r s t := by
  rw [trial,cosine_eval hm h,cosine_eval hm h.cycle,cosine_eval hm h.cycle.cycle,P]

theorem P_upper (a b c : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    P a b c r s t ≤ r+s+t := by
  unfold P
  linarith only [chord_max (cos_le_one a) hs ht,chord_max (cos_le_one b) ht hr,
    chord_max (cos_le_one c) hr hs]

theorem P_cycle (a b c r s t : ℝ) :
    P b c a s t r = P a b c r s t := by unfold P;ring

theorem P_scale (a b c r s t : ℝ) {d : ℝ} (hd : 0 < d) :
    P a b c (d*r) (d*s) (d*t) = d*P a b c r s t := by
  unfold P
  rw [scale _ _ _ hd.le,scale _ _ _ hd.le,scale _ _ _ hd.le]
  ring

namespace Fan
variable (f : Fan T)

theorem order (h : CATZero X) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (w : f.holds a b c) : cosine a b c ≤ f.axial := by
  let u := T.scale b f.y
  let v := T.scale c f.z
  let p := T.add h u v
  have he : T.normSq p = b^2+c^2+2*(b*c*T.pairing f.y f.z) := by
    unfold p u v
    rw [T.normSq_add,T.pairing_scale hb.le hc.le,T.normSq_scale hb.le,
      T.normSq_scale hc.le,f.hy,f.hz]
    ring
  have le : T.normSq p ≤ a*dist T.vertex p := by
    have hh := w p
    have hv := T.pairing_add_right h u v
    have hu := T.pairing_add_left h u v
    have hw := T.normSq_add h u v
    change T.normSq p = _ at hw
    change T.pairing u p = _ at hu
    change T.pairing v p = _ at hv
    rw [show T.pairing u p=b*T.pairing f.y p from T.pairing_scale_left hb.le _ _] at hu
    rw [show T.pairing v p=c*T.pairing f.z p from T.pairing_scale_left hc.le _ _] at hv
    have hx := Axis.lower T f.x p
    rw [f.len,one_mul] at hx
    linarith only [hw,hu,hv,hh,mul_le_mul_of_nonneg_left hx ha.le]
  have he' : dist T.vertex p ≤ a := by
    unfold ConeData.normSq at le
    by_contra! bad
    linarith only [le,mul_lt_mul_of_pos_right bad (ha.trans bad)]
  have hsq : T.normSq p ≤ a^2 := (sq_le_sq₀ dist_nonneg ha.le).mpr he'
  rw [cosine,axial,div_le_iff₀ (by positivity)]
  linarith only [hsq,he]

theorem angle_order (h : CATZero X) (hm : 0 < m) (hl : Legal m a b c)
    (w : f.holds (sin a) (sin b) (sin c)) : cos a ≤ f.axial :=
  (cosine_eval hm hl).symm.le.trans (f.order h (hm.trans_le hl.x.margin)
    (hm.trans_le hl.y.margin) (hm.trans_le hl.z.margin) w)

theorem charge_scale (A : Prices.Atlas K X) (hom : Homogeneous T A)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) {d : ℝ} (hd : 0 < d) :
    f.charge A (d*r) (d*s) (d*t) = d*f.charge A r s t := by
  have q := Axis.cost_scale A T hom {T.vertex,T.scale r f.x,T.scale s f.y,T.scale t f.z} hd
  rw [Finset.image_insert,Finset.image_insert,Finset.image_insert,Finset.image_singleton,T.scale_vertex hd.le,
    T.scale_mul hd.le hr,T.scale_mul hd.le hs,T.scale_mul hd.le ht] at q
  exact q

end Fan

end BOne.Circle
