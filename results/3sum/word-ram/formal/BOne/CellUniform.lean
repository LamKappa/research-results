import BOne.CellChange

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Fix a positive deficit. The estimates are uniform in the
penalty and in the dimension, including reciprocal dimension zero. -/
open Planar Gauss Real Tilt MeasureTheory
variable {K : Type} [Field K] (p : Sample K) {δ ε η : ℝ}

structure Margin (δ ρ c : ℝ) : Prop where
  hd : 0 < δ
  hr : 0 < ρ
  small : ρ ≤ 1
  hc : 0 < c
  floor : ∀ z ∈ Set.Icc (0:ℝ) 1, ∀ x : ℝ, |x| ≤ radiusCap δ+4 → c ≤ kernel z (x^2)
  vary : ∀ z ∈ Set.Icc (0:ℝ) 1, ∀ x : ℝ, |x| ≤ radiusCap δ →
    ∀ u v : ℝ, |u-x| ≤ 2*ρ → |v-x| ≤ 2*ρ → solo z u - solo z v ≤ δ/4

theorem uniform_margin (hd : 0 < δ) : ∃ ρ c, Margin δ ρ c := by
  let B := radiusCap δ+4
  have hB : 0 ≤ B := by unfold B radiusCap;positivity
  let S := Set.Icc (0:ℝ) 1 ×ˢ Set.Icc (-B) B
  have hc : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hn : S.Nonempty := ⟨(0,0),⟨le_rfl,zero_le_one⟩,neg_nonpos.mpr hB,hB⟩
  have hk : Continuous (fun x : ℝ × ℝ => kernel x.1 (x.2^2)) := by fun_prop
  obtain ⟨u,_,hm⟩ := hc.exists_isMinOn hn hk.continuousOn
  have hf : Continuous (fun x : ℝ × ℝ => solo x.1 x.2) :=
    solo_cont continuous_fst continuous_snd
  obtain ⟨r,hr,h⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hc.uniformContinuousOn_of_continuous hf.continuousOn) (δ/4) (by positivity)
  let ρ := min 1 (r/4)
  have hl : ρ ≤ 1 := min_le_left ..
  refine ⟨ρ,kernel u.1 (u.2^2),hd,by unfold ρ;positivity,hl,(kernel_bounds ..).1,?_,?_⟩
  · intro z hz x hx
    exact hm (a:=(z,x)) ⟨hz,abs_le.mp hx⟩
  intro z hz x hx v w hv hw
  have mem (y : ℝ) (hy : |y-x| ≤ 2*ρ) : (z,y) ∈ S := by
    refine ⟨hz,?_⟩
    have h1 := abs_le.mp hy
    have h2 := abs_le.mp hx
    change -B ≤ y ∧ y ≤ B
    unfold B
    constructor <;> linarith
  have he : dist (z,v) (z,w) ≤ r := by
    simp only [Prod.dist_eq,dist_self,max_le_iff,Real.dist_eq]
    have hr' : ρ ≤ r/4 := min_le_right ..
    have h1 := abs_le.mp hv
    have h2 := abs_le.mp hw
    exact ⟨hr.le,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  exact (le_abs_self _).trans (by simpa [Real.dist_eq] using h _ (mem _ hv) _ (mem _ hw) he)

variable {ρ c : ℝ} {p} {w : p.E}

theorem Focus.above (h : Focus p w η) (L : Transform) (m : Margin δ ρ c)
    (hx : |level p.i w| ≤ radiusCap δ) (hη : 0 < η) (ht : η ≤ 1)
    {u : ℝ} (hu : |u| ≤ 1) :
    c * p.size ≤ bill p.N p.e (Gauss.push w p.i u) := by
  have h1 := (h.band u).bill (p.mixture L) (score_meas _)
  have h2 : abs (|level p.i w+u| + wobble η u) ≤ radiusCap δ+4 := by
    rw [abs_of_nonneg (by unfold wobble;positivity : 0 ≤ |level p.i w+u| + wobble η u)]
    unfold wobble
    linarith only [hx,hu,abs_add_le (level p.i w) u,
      mul_le_mul ht (show 1+|u| ≤ (1:ℝ)+1 by linarith) (by positivity) zero_le_one]
  rw [←mass_eval] at h1
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (m.floor _ ⟨p.scale_bounds.1.le,p.scale_bounds.2⟩ _ h2)
    (le_of_lt h.good)).trans h1.1

end BOne.Cell
