import BOne.ArcLocal

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000
open scoped Classical Topology
namespace BOne.Arc
open Filter Set Real Gauss

variable {d x y z a b c t R : ℝ}
variable (q : Circle x y z a b c R)
include q

theorem Circle.neg :
    velocity x R⁻¹ + velocity y R⁻¹ + velocity z R⁻¹ < 0 := by
  have h1 := velocity_pair q.pos q.hx q.hy q.ha' q.hb (by linarith only [q.hc.1,q.sum])
  have h2 := velocity_pair q.pos q.hy q.hz q.hb q.hc (by linarith only [q.ha.1,q.sum])
  have h3 := velocity_pair q.pos q.hz q.hx q.hc q.ha' (by linarith only [q.hb.1,q.sum])
  linarith

theorem Circle.vary {P : ℝ → ℝ → ℝ → Prop}
    (hp : ∀ᶠ u : ℝ × ℝ × ℝ in 𝓝 (a,b,c), P u.1 u.2.1 u.2.2) :
    ∀ᶠ u : ℝ × ℝ in 𝓝 (y,z), ∃ a' b' c' R',
      Circle x u.1 u.2 a' b' c' R' ∧ P a' b' c' ∧ 0 ≤ cos a+cos (b'-c') := by
  let F := fun u : ℝ × ℝ × ℝ =>
    opening x u.1 + opening u.2.1 u.1 + opening u.2.2 u.1
  let o : ℝ × ℝ × ℝ := (R⁻¹,y,z)
  have hm : R⁻¹ ∈ Ioc (0:ℝ) R⁻¹ := ⟨inv_pos.mpr q.pos,le_rfl⟩
  have hx := bounded_cut q.pos q.hx q.ha' hm
  have hy := bounded_cut q.pos q.hy q.hb hm
  have hz := bounded_cut q.pos q.hz q.hc hm
  have hs : F (R⁻¹,(y,z))=π := by
    simp only [F,opening_at q.pos q.hx q.ha',opening_at q.pos q.hy q.hb,
      opening_at q.pos q.hz q.hc,q.sum]
  have hf : Continuous F := by unfold F opening;fun_prop
  have ht : Tendsto (fun u : ℝ × ℝ × ℝ => (opening x u.1,opening u.2.1 u.1,
      opening u.2.2 u.1)) (𝓝 o) (𝓝 (a,b,c)) := by
    have hd : Continuous (fun u : ℝ × ℝ × ℝ => (opening x u.1,opening u.2.1 u.1,
      opening u.2.2 u.1)) := by unfold opening;fun_prop
    simpa only [o,opening_at q.pos q.hx q.ha',opening_at q.pos q.hy q.hb,
      opening_at q.pos q.hz q.hc] using hd.tendsto o
  have hm' : ∀ᶠ u : ℝ × ℝ × ℝ in 𝓝 (a,b,c),
      u.1 < π/2 ∧ 0 < cos a + cos (u.2.1-u.2.2) := by
    have h : Continuous (fun u : ℝ × ℝ × ℝ => cos a+cos (u.2.1-u.2.2)) := by fun_prop
    have h0 := cross_pos q.hb q.hc
    rw [show gap b c=a by unfold gap;linarith only [q.sum]] at h0
    exact (continuousAt_fst.eventually (gt_mem_nhds q.ha.2)).and
      (h.continuousAt.eventually (lt_mem_nhds h0))
  let Q := fun u : ℝ × ℝ × ℝ => 0 < u.1 ∧ |u.1*x| < 1 ∧ |u.1*u.2.1| < 1 ∧
    |u.1*u.2.2| < 1 ∧ opening x u.1 < π/2 ∧
    0 < cos a+cos (opening u.2.1 u.1-opening u.2.2 u.1) ∧
    P (opening x u.1) (opening u.2.1 u.1) (opening u.2.2 u.1)
  have hq : ∀ᶠ u in 𝓝 o, Q u := by
    have c1 : Continuous (fun u : ℝ × ℝ × ℝ => |u.1*x|) := by fun_prop
    have c2 : Continuous (fun u : ℝ × ℝ × ℝ => |u.1*u.2.1|) := by fun_prop
    have c3 : Continuous (fun u : ℝ × ℝ × ℝ => |u.1*u.2.2|) := by fun_prop
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hm.1),
      c1.continuousAt.eventually (gt_mem_nhds hx),c2.continuousAt.eventually (gt_mem_nhds hy),
      c3.continuousAt.eventually (gt_mem_nhds hz),ht.eventually hm',ht.eventually hp]
      with u h h1 h2 h3 h4 h5 using ⟨h,h1,h2,h3,h4.1,h4.2,h5⟩
  have hd := ((opening_deriv hx).add (opening_deriv hy)).add (opening_deriv hz)
  filter_upwards [nearby_root F hf hs hd q.neg hq] with u hu
  obtain ⟨r,he,hr,h1,h2,h3,h4,h5,h6⟩ := hu
  change 0 < r at hr
  refine ⟨opening x r,opening u.1 r,opening u.2 r,r⁻¹,⟨inv_pos.mpr hr,
    ⟨(inside_angle h1).1,h4⟩,inside_angle h2,inside_angle h3,he,?_,?_,?_⟩,h6,h5.le⟩
  · rw [opening_cos h1,inv_mul_cancel_left₀ hr.ne']
  · rw [opening_cos h2,inv_mul_cancel_left₀ hr.ne']
  rw [opening_cos h3,inv_mul_cancel_left₀ hr.ne']

end BOne.Arc
