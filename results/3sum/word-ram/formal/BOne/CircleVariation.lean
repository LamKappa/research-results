import BOne.CircleEscape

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

theorem variation {r s t : ℝ} (ha : Angle m a) (hb : Angle m b)
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hv : ∀ᶠ u in 𝓝[>] (0:ℝ),
        P (a+u) (b-u) c r s t ≤ P a b c r s t) :
    height b t r ≤ height a s t := by
  have hu : HasDerivAt (fun u => chord (cos (a+u)) s t) (-height a s t) 0 := by
    have hd := (hasDerivAt_id' (0:ℝ)).const_add a
    have he : HasDerivAt (fun u => chord (cos u) s t) (-height a s t) (a+0) := by
      rw [add_zero];exact dh ha hs ht
    simpa only [Function.comp_def,mul_one] using! he.comp 0 hd
  have hw : HasDerivAt (fun u => chord (cos (b-u)) t r) (height b t r) 0 := by
    have hd := (hasDerivAt_id' (0:ℝ)).const_sub b
    have he : HasDerivAt (fun u => chord (cos u) t r) (-height b t r) (b-0) := by
      rw [sub_zero];exact dh hb ht hr
    simpa only [Function.comp_def,mul_neg_one,neg_neg] using! he.comp 0 hd
  have he : HasDerivAt (fun u => P (a+u) (b-u) c r s t)
      ((-height a s t+height b t r)/2) 0 :=
    ((hu.add hw).add_const (chord (cos c) r s)).div_const 2
  have hn : (-height a s t+height b t r)/2 ≤ 0 := by
    apply le_of_tendsto he.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin,hv] with u hp hm
    have hp : 0 < u := hp
    simp only [zero_add,add_zero,sub_zero,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hp.le) (sub_nonpos.mpr hm)
  linarith

namespace Peak
variable [CompleteSpace X] {f : Fan M.T}
  (q : Peak f M.A m ρ σ a b c r s t) (boundary : Boundary K) (hp : Geom.AdmitsPrices K)
include q boundary hp

theorem order (ha : a < π/2) (hb : m < sin b) : height b t r ≤ height a s t := by
  obtain ⟨hr,hs,ht⟩ := q.heights M.cat hp
  have hw : f.robust (sin a) (sin b) (sin c) :=
    q.perturb M.cat hp (N:=M) rfl rfl boundary
  have hb0 := q.legal.y.pos q.small
  let p := fun u : ℝ => (sin (a+u),sin (b-u),sin c)
  have hh : Tendsto p (𝓝 0) (𝓝 (sin a,sin b,sin c)) := by
    simpa [p] using (show Continuous p by unfold p;fun_prop).tendsto 0
  have hq := hh.eventually hw
  have h1 : ∀ᶠ u in 𝓝 (0:ℝ), m < sin (b-u) := by
    have hc : ContinuousAt (fun u => sin (b-u)) 0 := by fun_prop
    exact hc.eventually (lt_mem_nhds (by simpa using hb))
  refine variation (c:=c) q.legal.x q.legal.y hr hs ht ?_
  filter_upwards [self_mem_nhdsWithin,h1.filter_mono nhdsWithin_le_nhds,
    hq.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr ha)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb0)] with u h0 hsin hok h1' h2'
  have h0 : 0 < u := h0
  have hu : a+u ≤ π/2 := by linarith only [h1']
  refine q.maximum (a':=a+u) (b':=b-u) (c':=c) ?_ hok
  refine ⟨⟨add_nonneg q.legal.x.lo h0.le,hu,?_⟩,⟨(sub_pos.mpr h2').le,?_,hsin.le⟩,
    q.legal.z,by linarith only [q.legal.sum]⟩
  · exact q.legal.x.margin.trans
      (sin_le_sin_of_le_of_le_pi_div_two (by linarith only [pi_pos,q.legal.x.lo]) hu
        (le_add_of_nonneg_right h0.le))
  exact (sub_le_self _ h0.le).trans q.legal.y.hi
end Peak

end BOne.Circle
