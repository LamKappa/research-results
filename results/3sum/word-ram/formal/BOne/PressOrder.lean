import BOne.PressPerturb
import BOne.PressFee

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8400
set_option maxHeartbeats 620000
open scoped Classical Topology
namespace BOne.Press
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Energy Finset Filter Filtration

/-! Lattice submodularity plus a quadratic touch orders every
chosen optimizer pair at the touched fees. -/
variable {I : Type} [Fintype I] [DecidableEq I]

def Falling (Q : (I → ℝ) → ℝ) :=
  ∀ s t : I → ℝ, Pos s → s ≤ t → ∀ i, s i=t i → ∀ u : ℝ, 0 < u →
    Q (t+bump i u)+Q s ≤ Q (s+bump i u)+Q t

theorem cost_bump (x : I → ℝ) (i : I) (u : ℝ) : cost (bump i u) x = u*x i := by
  simp [cost,bump,ite_mul]

omit [Fintype I] in
theorem pos_bump {s : I → ℝ} (hs : Pos s) (i : I) {u : ℝ} (hu : 0 ≤ u) :
    Pos (s+bump i u) := by
  intro j
  exact add_pos_of_pos_of_nonneg (hs j) (by unfold bump;split <;> simp [hu])

variable {K : Type} [Field K] [Infinite K] [Nonempty I]
  {f : Tensor K (Option I) →+* NNReal} (hf : Monotone f)
  {d w r : ℝ} (hd : 0 < d) {x y s t : I → ℝ}

include hf hd
theorem Optimal.support (h : Optimal f d s x w) (i : I) (u : ℝ)
    (hp : Pos (s+bump i u)) :
    price f d s - u*x i ≤ price f d (s+bump i u) := by
  have q := h.toBelow.all hf hd hp
  rw [cost_add,cost_bump,h.norm,←h.eq] at q
  linarith only [q]

theorem Optimal.minus (h : Optimal f d s x w) (i : I) (u : ℝ)
    (hp : Pos (s-bump i u)) :
    price f d s + u*x i ≤ price f d (s-bump i u) := by
  have q := h.toBelow.all hf hd hp
  rw [cost_sub,cost_bump,h.norm,←h.eq] at q
  linarith only [q]

theorem Optimal.reverse (hx : Optimal f d s x w) (hy : Optimal f d t y r)
    (hs : Pos s) (ht : Pos t) (p : I) (he : Same p s t) (hp : s p<t p) : y p ≤ x p := by
  have eq : t-s = bump p (t p-s p) := by
    ext j
    by_cases hj : j=p
    · simp [bump,hj]
    simp [bump,hj,he j hj]
  have ex : cost t x = (t p-s p)*x p + d := by
    rw [←hx.norm,←cost_bump,←eq,cost_sub,sub_add_cancel]
  have ey : cost s y = d-(t p-s p)*y p := by
    rw [←hy.norm,←cost_bump,←eq,cost_sub,sub_sub_cancel]
  have u := hx.toBelow.all hf hd ht
  have v := hy.toBelow.all hf hd hs
  rw [←hx.eq,ex] at u
  rw [←hy.eq,ey] at v
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
  linarith only [u,v]

theorem forward (hQ : Falling (price f d)) (e : I → ℝ)
    (hh : Touched (fun z => price f d (s+z)+price f d (t+z)) e)
    (hx : Optimal f d (s+e) x w) (hy : Optimal f d (t+e) y r)
    (hs : Pos (s+e)) (ht : Pos (t+e)) (hle : s ≤ t)
    (i : I) (hi : s i = t i) : x i ≤ y i := by
  obtain ⟨c,hc⟩ := hh
  let u := s+e
  let v := t+e
  have tend : Tendsto (fun z : ℝ => c*z) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,id_eq] using ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0)).const_mul c)
  apply sub_nonpos.mp
  apply ge_of_tendsto tend
  filter_upwards [self_mem_nhdsWithin,hc i,
    (perturb u i).2.eventually (isOpen_pos.mem_nhds hs),
    (perturb v i).2.eventually (isOpen_pos.mem_nhds ht)] with z hz h h1 h2
  have hz : 0 < z := hz
  have h3 := hQ u v hs (add_le_add_left hle _)
    i (by simp [u,v,hi]) z hz
  have h4 := hy.support hf hd i z (pos_bump ht i hz.le)
  have h5 := hx.minus hf hd i z h1
  have h6 := hy.minus hf hd i z h2
  rw [←add_assoc s,←add_assoc t,←add_sub_assoc s,←add_sub_assoc t] at h
  apply le_of_mul_le_mul_left _ hz
  unfold u v at h3
  linarith only [h,h3,h4,h5,h6]

end BOne.Press
