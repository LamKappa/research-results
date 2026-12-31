import BOne.CircleStrict

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 770000
open scoped Classical Topology
namespace BOne.Circle
open Filter Set Real

/-! Rescale the two inverse-radius points so they have the same
strictly lower obstacle. Their weighted mean is the central point. -/
open Gain

def correction (f : ℝ → ℝ) (t : ℝ) := (f t+f (-t))/(2*f t)

theorem correction_cont {f : ℝ → ℝ} (hf : ContinuousAt f 0) (hp : 0 < f 0) :
    Tendsto (correction f) (𝓝 0) (𝓝 1) := by
  have hq : ContinuousAt (fun u : ℝ => f (-u)) 0 := by
    have h : ContinuousAt f (-(0:ℝ)) := by rwa [neg_zero]
    exact h.comp continuousAt_id.neg
  have he : ContinuousAt (correction f) 0 :=
    (hf.add hq).div (hf.const_mul 2) (by positivity)
  have e : correction f 0 = 1 := by
    unfold correction
    rw [neg_zero,←two_mul,div_self (by positivity)]
  simpa only [e] using he.tendsto

theorem correction_average {f : ℝ → ℝ} {t : ℝ} (hp : 0 < f t) (hm : 0 < f (-t)) :
    ∃ v ∈ Icc (0:ℝ) 1,
      (1-v)*correction f t=1/2 ∧ v*correction f (-t)=1/2 := by
  have hu := add_pos hp hm
  refine ⟨f (-t)/(f t+f (-t)),⟨by positivity,(div_le_one hu).mpr
    (le_add_of_nonneg_left hp.le)⟩,?_,?_⟩
  · unfold correction
    field_simp
    ring
  unfold correction
  rw [neg_neg]
  field_simp
  ring

variable {a b σ ρ c x y : ℝ}

theorem improves (ha : 0 < obstacle a b σ ρ x y) {t : ℝ}
    (hp : 0 < invH a b σ ρ x y t) (hm : 0 < invH a b σ ρ x y (-t))
    (he : 2*invH a b σ ρ x y 0 < invH a b σ ρ x y t + invH a b σ ρ x y (-t)) :
    let r := correction (invH a b σ ρ x y) t
    obstacle a b σ ρ (r*(x+t)) (r*y) < obstacle a b σ ρ x y := by
  intro r
  have hr : 0 < r := by unfold r correction;positivity
  rw [obstacle_scale _ _ _ _ _ _ hr]
  have hq : 0 < obstacle a b σ ρ (x+t) y := inv_pos.mp hp
  apply (inv_lt_inv₀ ha (div_pos hq hr)).mp
  rw [inv_div,div_eq_mul_inv]
  change _ < ((invH a b σ ρ x y t + invH a b σ ρ x y (-t))/(2*invH a b σ ρ x y t))
      * invH a b σ ρ x y t
  rw [show ∀ u : ℝ, u/(2*invH a b σ ρ x y t) * invH a b σ ρ x y t = u/2
    by intro u;field_simp]
  have e0 : invH a b σ ρ x y 0 = (obstacle a b σ ρ x y)⁻¹ := by rw [invH,add_zero]
  rw [e0] at he
  linarith only [he]

theorem Box.bump (q : Box a b σ ρ c x y) (P : ℝ → ℝ → Prop)
    (near : ∀ᶠ z : ℝ × ℝ in 𝓝 (x,y), P z.1 z.2) :
    ∃ s u t w v : ℝ, P s u ∧ P t w ∧ v ∈ Icc (0:ℝ) 1 ∧
      mix s t v = x ∧ mix u w v = y ∧
      obstacle a b σ ρ s u < obstacle a b σ ρ x y ∧
      obstacle a b σ ρ t w < obstacle a b σ ρ x y := by
  let f := invH a b σ ρ x y
  have hp : 0 < f 0 := by simpa only [f,invH,add_zero] using inv_pos.mpr q.pos
  have hj := correction_cont q.cont hp
  let G (t : ℝ) := (correction f t*(x+t),correction f t*y)
  have hl : Tendsto G (𝓝 0) (𝓝 (x,y)) := by
    have hx : Tendsto (fun t : ℝ => x+t) (𝓝 0) (𝓝 x) := by
      simpa only [add_zero] using (show Continuous (fun t : ℝ => x+t) by fun_prop).tendsto 0
    simpa only [one_mul] using! (hj.mul hx).prodMk_nhds (hj.mul_const y)
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), P (G t).1 (G t).2 ∧ 0 < f t := (hl.eventually near).and q.positive
  have ng := (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) by
      simpa using (continuous_neg.tendsto (0:ℝ))).eventually ev
  obtain ⟨t,⟨⟨ht,ht'⟩,⟨hu,hu'⟩⟩,he⟩ := (((ev.and ng).filter_mono nhdsWithin_le_nhds).and
    q.strict).exists
  obtain ⟨v,hv,hv1,hv2⟩ := correction_average ht' hu'
  refine ⟨_,_,_,_,v,ht,hu,hv,?_,?_,improves q.pos ht' hu' he,?_⟩
  · simp only [G,mix,←mul_assoc,hv1,hv2]
    ring
  · simp only [G,mix,←mul_assoc,hv1,hv2]
    ring
  exact improves q.pos hu' (by rwa [neg_neg]) (by rw [neg_neg,add_comm];exact he)

end BOne.Circle
