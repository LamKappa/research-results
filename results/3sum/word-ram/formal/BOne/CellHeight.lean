import BOne.CellRich

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Positivity persists with a uniform slack in the weighted
threshold. This uses the cost of tightening, not just continuity of
the displayed trial. -/
open Planar Gauss Real Tilt MeasureTheory
variable {K : Type} [Field K] (p : Sample K) {δ ε η : ℝ} {ρ C : ℝ} 
variable {p} {w : p.E}
variable (q : Rich p w δ ρ C η ε)
include q

theorem Rich.high :
    ρ/2 < p.r * level p.i w + p.s * level p.j w + p.t * level p.k w := by
  by_contra! hs
  let f : p.E → p.E := fun i => Gauss.push w i (-ρ)
  let n := bary (f p.i) (f p.j) (f p.k) p.r p.s p.t
  have hm : ∀ᵐ g ∂bias p.N p.e, score n g < 0 := by
    filter_upwards [q.focus.almost] with g hg
    obtain ⟨hne,h0,h1,h2,h3⟩ := hg
    have hR : 0 < rescale p.E g := mul_pos
      (sqrt_pos.mpr p.scale_bounds.1) (norm_pos_iff.mpr hne)
    have h4 : p.r*level p.i (ray g)+p.s*level p.j (ray g)+p.t*level p.k (ray g) ≤ ρ/2+η := by
      linarith only [hs,mul_le_mul_of_nonneg_left (abs_lt.mp h1).2.le p.d.hr.le,
        mul_le_mul_of_nonneg_left (abs_lt.mp h2).2.le p.d.hs.le,
        mul_le_mul_of_nonneg_left (abs_lt.mp h3).2.le p.d.ht.le,congrArg (· * η) p.d.sum]
    have h5 : ρ/2+η < ρ * ⟪ray g,w⟫ := by
      linarith only [mul_lt_mul_of_pos_left (abs_lt.mp h0).1 q.m.hr,
        mul_le_mul_of_nonneg_right q.m.small q.eta.le,q.tiny,q.m.hr]
    rw [show n = bary (f p.i) (f p.j) (f p.k) p.r p.s p.t from rfl,score_bary]
    simp only [f,push_score _ _ _ hne]
    have hx := mul_lt_mul_of_pos_left (h4.trans_lt h5) hR
    linarith only [hx,congrArg (· * (ρ * ⟪ray g,w⟫ * rescale p.E g)) p.d.sum]
  have h := p.d.mass_bound q.fl p.N p.e (f p.i) (f p.j) (f p.k)
  rw [mass_zero p.N p.e n hm] at h
  have ht := p.d.change q.fl p.N p.e w p.i p.j p.k q.focus.axis q.focus.neg q.m.hr.le
  have h1 := q.drop
  have h2 : oneHit p.N p.e (f p.j) - oneHit p.N p.e p.j ≤ p.size*(δ/4) := q.cycle.drop
  have h3 : oneHit p.N p.e (f p.k) - oneHit p.N p.e p.k ≤ p.size*(δ/4) := q.cycle.cycle.drop
  have hr := q.raw
  unfold Sample.raw deficit at hr
  dsimp only [f] at h h2 h3 ht
  linarith only [ht,h,h1,h2,h3,hr,mul_pos q.m.hd q.pos,
    p.d.comparison_nn p.N p.e p.i p.j p.k]

end BOne.Cell
