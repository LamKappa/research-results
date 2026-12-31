import BOne.CellFocus
import BOne.GaussShift

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! At a positive fixed deficit all three levels lie in a bounded
interval, uniformly over the horizontal dimension. -/
open Planar Gauss Real Tilt MeasureTheory
variable {K : Type} [Field K] (p : Sample K) {δ ε η : ℝ}

def Sample.scale (p : Sample K) := dim p.E
def radiusCap (δ : ℝ) := 1+√(2/δ)
theorem Sample.scale_bounds : p.scale ∈ Set.Ioc (0:ℝ) 1 := dim_bounds (dimension _ p.he)
theorem Sample.mixture (L : Transform) : Mixture (bias p.N p.e) p.scale (rescale p.E) :=
  mix p.N p.e L p.he

variable {p} {w : p.E}

theorem Focus.band (h : Focus p w η) (u : ℝ) :
    Band (bias p.N p.e) (rescale p.E) (score (Gauss.push w p.i u))
      (level p.i w+u) (wobble η u) := by
  filter_upwards [h.almost] with g hg
  exact controlled w p.i u hg.1 hg.2.1 hg.2.2.1

theorem Focus.original (h : Focus p w η) :
    Band (bias p.N p.e) (rescale p.E) (score p.i) (level p.i w) η := by
  simpa [push_zero,wobble] using h.band 0

theorem bound_kernel {z u : ℝ} (hu : 0 ≤ u) (hd : 0 < δ) (hw : z ∈ Set.Icc (0:ℝ) 1)
    (h : δ ≤ kernel z (u^2)) : u ≤ √(2/δ) := by
  rw [kernel_eq hw (sq_nonneg _)] at h
  have he := h.trans (radial_decay hw (sq_nonneg _))
  rw [←one_div,le_div_iff₀ (by positivity)] at he
  exact (le_sqrt hu (by positivity)).mpr ((le_div_iff₀ hd).mpr (by linarith))

theorem Focus.bounded (h : Focus p w η) (fl : Flat K) (L : Transform)
    (hη : η ≤ 1) (hε : 0 ≤ ε) (hd : 0 < δ) (hD : δ * p.size < p.value ε) :
    |level p.i w| ≤ radiusCap δ := by
  have h1 := net_le (M:=p.M) (H:=p.H) (x:=p.x) (y:=p.y) (z:=p.z)
    p.N p.e p.i p.j p.k p.r p.s p.t ε hε
  have he : δ * p.size < min (oneHit p.N p.e p.i) (mass p.N p.e-oneHit p.N p.e p.i) :=
    lt_of_lt_of_le (hD.trans_le h1) (le_min (p.d.deficit_one fl p.N p.e p.i p.j p.k)
      (p.d.deficit_upper fl p.N p.e p.i p.j p.k))
  have hh := single_range h.original (p.mixture L) (score_meas _)
  rw [←mass_eval,mul_comm (mass p.N p.e)] at hh
  have hi := le_of_mul_le_mul_right (he.le.trans hh) h.good
  have hu := bound_kernel (le_max_left ..) hd
    ⟨p.scale_bounds.1.le,p.scale_bounds.2⟩ hi
  unfold radiusCap
  linarith only [hη,(le_max_right ..).trans hu]

theorem Focus.retain (h : Focus p w η) (fl : Flat K) (L : Transform)
    (hη : η ≤ 1) (hε : 0 ≤ ε) (hd : 0 < δ) (hD : δ * p.size < p.value ε) :
    |level p.i w| ≤ radiusCap δ ∧ |level p.j w| ≤ radiusCap δ ∧
      |level p.k w| ≤ radiusCap δ := by
  have h' : δ * p.cycle.size < p.cycle.value ε := by rw [p.cycle_value];exact hD
  exact ⟨h.bounded fl L hη hε hd hD,h.cycle.bounded fl L hη hε hd h',
    h.cycle.cycle.bounded fl L hη hε hd (by rw [p.cycle.cycle_value];exact h')⟩

end BOne.Cell
