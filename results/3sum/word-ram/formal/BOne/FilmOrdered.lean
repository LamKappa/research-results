import BOne.FilmChord

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 620000
open scoped Classical
namespace BOne.Filtration
open OAI.LinearAlgebra.MatrixExponent Spectral Rectangle Profile Finset

/-! Ordered segments, including fixed or repeated coordinates. -/
open Filter Topology
variable {I K : Type} [Fintype I] [Nonempty I] [DecidableEq I] [Field K] [Infinite K]
  (p : I) (f : Tensor K (Option I) →+* NNReal) (hf : Monotone f) {a : ℝ} {x y : I → ℝ}

include hf
theorem ordered_concave (ha : 0 < a)
    (he : ∀ n : ℕ, 0 < n → (f (Tensor.shared K (old p) n):ℝ) = (n:ℝ)^a)
    (hx : ∀ i, 0 < x i) (hp : x p = y p)
    (ho : x ≤ y) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (1-t)*height f a x + t*height f a y ≤ height f a (blend x y t) := by
  have hy (i) := (hx i).trans_le (ho i)
  let u (s : ℝ) (i : I) := if i=p then y i else y i + s
  have hu : Continuous u := by
    apply continuous_pi
    intro i
    by_cases hh : i=p <;> simp only [u,hh,↓reduceIte] <;> fun_prop
  have heq : u 0=y := by funext i;simp [u]
  have hl : Tendsto u (𝓝[>] 0) (𝓝 y) := by
    rw [←heq]
    exact (hu.tendsto 0).mono_left nhdsWithin_le_nhds
  have hr : Continuous (fun z => blend x z t) := by unfold blend;fun_prop
  have hv := (height_continuous f hf a hy).tendsto.comp hl
  have hv' := (height_continuous f hf a (blend_pos hx hy ht)).tendsto.comp
    ((hr.tendsto y).comp hl)
  refine le_of_tendsto_of_tendsto ((hv.const_mul t).const_add _) hv' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  exact strict_average p f hf ha he hx (y:=u s)
    (fun i => by unfold u;split <;> linarith [hy i])
    (by simp [u,hp]) (fun i hi => by simp [u,hi];linarith [ho i]) ht

end BOne.Filtration
