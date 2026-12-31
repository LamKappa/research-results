import BOne.CircleDual

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 770000
open scoped Classical Topology
namespace BOne.Circle
open Filter Set Real

variable {a b σ ρ c x y : ℝ}

theorem obstacle_cont (a b σ ρ : ℝ) (hx : 0 < x) (hy : 0 < y) :
    ContinuousAt (fun u : ℝ => obstacle a b σ ρ u y) x := by
  have hv (e) : ContinuousAt (fun u => overlap e u y) x := by
    have hc : ContinuousAt (fun u => span e u y) x := by
      unfold span chord
      fun_prop
    exact continuousAt_const.div hc (span_pos e hx hy).ne'
  exact (((hv a).const_mul 2).sub ((hv b).const_mul σ)).add
    (((continuousAt_id.inv₀ hx.ne').add_const y⁻¹).const_mul ρ)

theorem Box.support (q : Box a b σ ρ c x y) {h : ℝ} (hh : 0 < x+h) :
    h*linear a b σ ρ x y + h^2*bend a b σ ρ x y h ≤
      span a x y^2*(obstacle a b σ ρ x y)^2*
        ((obstacle a b σ ρ (x+h) y)⁻¹-(obstacle a b σ ρ x y)⁻¹) := by
  have h0 : ∀ x, obstacle a b σ ρ x y =
      2*(1-a)/span a x y - σ*(1-b)/span b x y + ρ*(x⁻¹+y⁻¹) := by
    intro u
    rw [obstacle,overlap,overlap,mul_div_assoc,mul_div_assoc]
  have he := dual (span_pos a q.pos_x q.pos_y) (span_pos b q.pos_x q.pos_y)
    (span_pos a hh q.pos_y) (span_pos b hh q.pos_y) q.pos_x hh
    (delta_span q.ha q.pos_x q.pos_y hh) (mul_nonneg q.hs (sub_nonneg.mpr q.hb))
    (h0 x) (h0 (x+h)) q.pos (obstacle_pos hh q.pos_y q.less q.hab q.hb q.hs' q.hp)
  refine le_trans (le_of_eq ?_) he
  rw [accel_step q.ha q.pos_x q.pos_y hh,
      accel_step (q.ha.trans q.hab) q.pos_x q.pos_y hh]
  unfold bend linear coefficient tax
  ring

def invH (a b σ ρ x y t : ℝ) := (obstacle a b σ ρ (x+t) y)⁻¹

namespace Box
variable (q : Box a b σ ρ c x y)
include q

theorem positive : ∀ᶠ t in 𝓝 (0:ℝ), 0 < invH a b σ ρ x y t := by
  filter_upwards [lt_mem_nhds (neg_lt_zero.mpr q.pos_x)] with t ht
  exact inv_pos.mpr (obstacle_pos (by linarith : 0 < x+t) q.pos_y q.less q.hab q.hb q.hs' q.hp)

theorem cont : ContinuousAt (invH a b σ ρ x y) 0 := by
  have hc : ContinuousAt (fun t => obstacle a b σ ρ (x+t) y) 0 := by
    have h := obstacle_cont a b σ ρ q.pos_x q.pos_y
    have e : ContinuousAt (fun u => obstacle a b σ ρ u y) (x+0) := by rwa [add_zero]
    exact e.comp (continuousAt_const.add continuousAt_id)
  exact hc.inv₀ (by rw [add_zero];exact q.pos.ne')

theorem strict : ∀ᶠ t in 𝓝[>] (0:ℝ),
    2*invH a b σ ρ x y 0 < invH a b σ ρ x y t + invH a b σ ρ x y (-t) := by
  have hl := q.local_pos
  have hm : ∀ᶠ t in 𝓝 (0:ℝ), 0 < bend a b σ ρ x y (-t) :=
    (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) by
      simpa using (continuous_neg.tendsto (0:ℝ))).eventually hl
  filter_upwards [hl.filter_mono nhdsWithin_le_nhds,hm.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds q.pos_x)] with t h1 h2 ht hu
  have ht : 0 < t := ht
  have l := q.support (add_pos q.pos_x ht)
  have r := q.support (show 0 < x+ -t by linarith only [show t < x from hu])
  have e := add_pos (mul_pos (sq_pos_of_pos ht) h1) (mul_pos (sq_pos_of_ne_zero
    (neg_ne_zero.mpr ht.ne')) h2)
  unfold invH
  rw [add_zero]
  apply lt_of_mul_lt_mul_left _ (by positivity :
    0 ≤ span a x y^2 * obstacle a b σ ρ x y^2)
  linarith only [l,r,e]
end Box

end BOne.Circle
