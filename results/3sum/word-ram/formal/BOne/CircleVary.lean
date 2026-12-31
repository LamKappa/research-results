import BOne.CircleSupport
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 770000
open scoped Classical Topology
namespace BOne.Circle
open Filter Set Real
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Radial Word3
variable {X K : Type} [MetricSpace X] [Field K] {T : ConeData X}
  {a b c m r s t : ℝ} {σ ρ d : ℝ}
variable {M : Model K X} {A : Prices.Atlas K X}

/-! At fixed first angle we can adjust the other two to keep the
spectator edge tangent. The intermediate value argument is local. -/

theorem cos_cross {x y : ℝ}
    (hb : Angle m b) (hc : Angle m c)
    (hx : 0 < x) (hy : 0 < y) (he : y*cos b=x*cos c)
    {w : ℝ} (hw : 0 < w)
    (h1 : Angle m (b+w)) (h2 : Angle m (c-w)) :
    y*cos (b+w) - x*cos (c-w) < 0 := by
  have e1 := cos_lt_cos_of_nonneg_of_le_pi_div_two hb.lo h1.hi (lt_add_of_pos_right _ hw)
  have e2 := cos_lt_cos_of_nonneg_of_le_pi_div_two h2.lo hc.hi (sub_lt_self c hw)
  linarith only [he,mul_lt_mul_of_pos_left e1 hy,mul_lt_mul_of_pos_left e2 hx]

theorem find_cross {x y : ℝ} {R : ℝ → ℝ → Prop}
    (hb : Angle m b) (hc : Angle m c) (hx : 0 < x) (hy : 0 < y) (he : y*cos b=x*cos c)
    (h : ∀ᶠ z in 𝓝 (0:ℝ), Angle m (b+z) ∧ Angle m (c-z) ∧ R (b+z) (c-z)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (x,y), ∃ u v, R u v ∧ p.2*cos u=p.1*cos v := by
  obtain ⟨w,hw,he'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  have ok {u : ℝ} (hu : u ∈ Icc (-w) w) : Angle m (b+u) ∧ Angle m (c-u) ∧ R (b+u) (c-u) :=
    he' (by rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_le]; exact hu)
  have e := neg_le_self hw.le
  obtain ⟨p1,p2,_⟩ := ok (right_mem_Icc.mpr e)
  obtain ⟨m1,m2,_⟩ := ok (left_mem_Icc.mpr e)
  rw [←sub_eq_add_neg] at m1
  rw [sub_neg_eq_add] at m2
  have hp := cos_cross hb hc hx hy he hw p1 p2
  have hm := cos_cross hc hb hy hx he.symm hw m2 m1
  let G (z : ℝ) (u : ℝ × ℝ) := u.2*cos (b+z)-u.1*cos (c-z)
  have hf (z) : ContinuousAt (G z) (x,y) := by unfold G;fun_prop
  have ho : G w (x,y)<0 := hp
  have hl : 0<G (-w) (x,y) := by
    simp only [G,←sub_eq_add_neg,sub_neg_eq_add]
    linarith only [hm]
  filter_upwards [(hf w).eventually (gt_mem_nhds ho),(hf _).eventually (lt_mem_nhds hl)]
    with p hp hm
  have ht : ContinuousOn (fun z => G z p) (Icc (-w) w) := by unfold G;fun_prop
  obtain ⟨z,hz,heq⟩ := intermediate_value_Icc' e ht (show (0:ℝ) ∈ Icc (G w p) (G (-w) p)
    from ⟨hp.le,hm.le⟩)
  exact ⟨_,_,(ok hz).2.2,sub_eq_zero.mp heq⟩

namespace Peak
variable [CompleteSpace X] {f : Fan M.T}
  (q : Peak f M.A m ρ σ a b c r s t) (boundary : Boundary K) (hp : Geom.AdmitsPrices K)
include q boundary hp

theorem vary :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (cos b,cos c),
    ∃ u v, (Legal m a u v ∧ f.OK a u v) ∧ p.2*cos u = p.1*cos v := by
  have hb := q.rotate.acute boundary hp
  have hc := q.rotate.rotate.acute boundary hp
  have hw := q.perturb M.cat hp (N:=M) rfl rfl boundary
  have hl : Tendsto (fun z => (sin a,sin (b+z),sin (c-z))) (𝓝 0) (𝓝 (sin a,sin b,sin c)) := by
    simpa using (show Continuous (fun z => (sin a,sin (b+z),sin (c-z))) by fun_prop).tendsto 0
  have hb' : Tendsto (fun z => b+z) (𝓝 0) (𝓝 b) := by
    simpa only [add_zero] using (show Continuous (fun z => b+z) by fun_prop).tendsto 0
  have hc' : Tendsto (fun z => c-z) (𝓝 0) (𝓝 c) := by
    simpa only [sub_zero] using (show Continuous (fun z => c-z) by fun_prop).tendsto 0
  refine find_cross q.legal.y q.legal.z hb.cospos hc.cospos (mul_comm _ _) ?_
  filter_upwards [hl.eventually hw,hb'.eventually hb.inside,hc'.eventually hc.inside]
    with z hz hu hv
  exact ⟨hu,hv,⟨q.legal.x,hu,hv,by linarith only [q.legal.sum]⟩,hz⟩

end Peak

end BOne.Circle
