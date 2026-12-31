import BOne.PressOrder

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8400
set_option maxHeartbeats 620000
open scoped Classical Topology
namespace BOne.Press
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Energy Finset Filter Filtration

/-! The finite fee inequality, for arbitrary fees and no hypothesis
about uniqueness or strict positivity of old coordinates. -/
variable {I K : Type} [Fintype I] [DecidableEq I] [Nonempty I] [Field K] [Infinite K]
  {f : Tensor K (Option I) →+* NNReal} {d a u : ℝ} {s t : I → ℝ}

theorem exp_cont (a : ℝ) (hf : Monotone f) (hd : 0 < d) (hs : Pos s) :
    ContinuousAt (fun z => expCost d a (price f d (s+z))) 0 := by
  have c : ContinuousAt (price f d) (s+0) := by rw [add_zero];exact cont f hf hd hs
  exact ((c.comp (continuousAt_const.add continuousAt_id)).neg.div_const _).rexp

theorem finite_price (p : I) (hf : Monotone f) (hd : 0 < d)
    (ha : 0 < a) (hb : a < 1) (he : Share p f a)
    (hQ : Falling (price f d)) (hs : Pos s) (ht : Pos t)
    (hp : Same p s t) (hi : s p < t p) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    expCost d a (price f d (blend s t u)) ≤
      mid u (expCost d a (price f d s)) (expCost d a (price f d t)) := by
  by_contra! bad
  let F := fun z => price f d (s+z)+price f d (t+z)
  let G := fun z => mid u (expCost d a (price f d (s+z))) (expCost d a (price f d (t+z)))
  let H := fun z => expCost d a (price f d (blend s t u + z))
  have cg : ContinuousAt G 0 := ((exp_cont a hf hd hs).const_mul _).add
    ((exp_cont a hf hd ht).const_mul _)
  have ch : ContinuousAt H 0 := exp_cont a hf hd (blend_pos hs ht hu)
  have ev : ∀ᶠ z in 𝓝 0, (Pos (s+z) ∧ Pos (t+z) ∧ G z < H z) ∧ ContinuousAt F z := by
    have h0 (s : I → ℝ) (h : Pos s) : ∀ᶠ z in 𝓝 0, Pos (s+z) :=
      (show Tendsto (fun z => s+z) (𝓝 0) (𝓝 s) by
        have hc : Continuous (fun z : I → ℝ => s+z) := by fun_prop
        simpa only [add_zero] using hc.tendsto 0).eventually (isOpen_pos.mem_nhds h)
    have h1 : G 0 < H 0 := by simpa [G,H] using bad
    filter_upwards [h0 s hs,h0 t ht,cg.tendsto.eventually_lt ch.tendsto h1]
      with z h₁ h₂ h₃
    exact ⟨⟨h₁,h₂,h₃⟩,((cont f hf hd h₁).comp (continuousAt_const.add continuousAt_id)).add
      ((cont f hf hd h₂).comp (continuousAt_const.add continuousAt_id))⟩
  obtain ⟨z,⟨h₁,h₂,h₃⟩,hc⟩ := nearby F ev
  obtain ⟨x,w,hx⟩ := optimal f hf hd h₁
  obtain ⟨y,r,hy⟩ := optimal f hf hd h₂
  have same : Same p (s+z) (t+z) := fun i hii => by simp [hp i hii]
  have le : s ≤ t := fun i => by
    by_cases h : i=p
    · exact h.symm ▸ hi.le
    exact (hp i h).le
  have fee := hx.reverse hf hd hy h₁ h₂ p same (add_lt_add_left hi _)
  have ord (i : I) (h : i≠p) := forward hf hd hQ z hc hx hy h₁ h₂ le i (hp i h)
  have hi' := interpolate p hf hd ha hb he h₁ h₂ hx hy same fee ord hu
  have eq : blend (s+z) (t+z) u = blend s t u + z := by
    funext i
    simp only [blend,Pi.add_apply]
    ring
  rw [eq] at hi'
  exact h₃.not_ge hi'

def Fee (Q : (I → ℝ) → ℝ) (p : I) (g : ℝ) :=
  ∀ s t : I → ℝ, Pos s → Pos t → Same p s t → s p < t p →
    ∀ u ∈ Set.Icc (0:ℝ) 1,
    Real.exp ((Q s - Q (blend s t u))/g) ≤ (1-u)+u*Real.exp ((Q s-Q t)/g)

theorem fee (p : I) (hf : Monotone f) (hd : 0 < d)
    (ha : 0 < a) (hb : a < 1) (he : Share p f a) (hQ : Falling (price f d)) :
    Fee (price f d) p (d*(1-a)) := by
  intro s t hs ht hp hi u hu
  have h := finite_price p hf hd ha hb he hQ hs ht hp hi hu
  have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos (price f d s/(d*(1-a)))).le
  unfold expCost mid at hh
  rw [mul_add,←Real.exp_add,mul_left_comm _ (1-u),mul_left_comm _ u,
    ←Real.exp_add,←Real.exp_add,neg_div,neg_div,add_neg_cancel,Real.exp_zero,mul_one] at hh
  simpa only [sub_div,neg_div,←sub_eq_add_neg] using hh

end BOne.Press
