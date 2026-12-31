import BOne.CellUniform

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

open Planar Gauss Real Tilt MeasureTheory
variable {K : Type} [Field K] (p : Sample K) {δ ε η : ℝ} {ρ C : ℝ} 
variable {p} {w : p.E}

structure Rich (p : Sample K) (w : p.E) (δ ρ C η ε : ℝ) : Prop where
  fl : Flat K
  L : Transform
  m : Margin δ ρ C
  eps : 0 < ε
  eta : 0 < η
  tiny : η ≤ ρ/8
  focus : Focus p w η
  surplus : δ * p.size < p.value ε

variable (q : Rich p w δ ρ C η ε)
include q
theorem Rich.cycle : Rich p.cycle w δ ρ C η ε := by
  refine ⟨q.fl,q.L,q.m,q.eps,q.eta,q.tiny,q.focus.cycle,?_⟩
  rw [p.cycle_value]
  exact q.surplus

theorem Rich.pos : 0 < p.size := q.focus.good
theorem Rich.small : η ≤ 1 := by linarith only [q.tiny,q.m.small]
theorem Rich.bound : |level p.i w| ≤ radiusCap δ :=
  q.focus.bounded q.fl q.L q.small q.eps.le q.m.hd q.surplus

theorem Rich.pay {u : ℝ} (hu : |u| ≤ 1) :
    C*p.size ≤ bill p.N p.e (Gauss.push w p.i u) :=
  q.focus.above q.L q.m q.bound q.eta q.small hu

theorem Rich.raw : δ * p.size < p.raw :=
  q.surplus.trans_le (net_le _ _ _ _ _ _ _ _ _ q.eps.le)

theorem Rich.weight : C*ε^2 < p.r := by
  have he := q.eps
  have hr := p.d.hr
  have hb : C*p.size ≤ bill p.N p.e p.i := by
    simpa only [push_zero] using q.pay (show |(0:ℝ)| ≤ 1 by norm_num)
  have hv : ε * fee p.N p.e p.i p.j p.k p.r p.s p.t ε < p.size := by
    have h0 := (mul_pos q.m.hd q.pos).trans q.surplus
    unfold Sample.value net at h0
    exact (sub_pos.mp h0).trans_le (p.d.deficit_mass q.fl _ _ _ _ _)
  have h1 : ε * (ε/p.r*(C*p.size)) < p.size := by
    apply lt_of_le_of_lt _ hv
    apply mul_le_mul_of_nonneg_left _ he.le
    refine (mul_le_mul (rate_margin _) hb (mul_nonneg q.m.hc.le q.pos.le)
        (rate_pos ..).le).trans ?_
    exact (le_add_of_nonneg_right (mul_nonneg (rate_pos ..).le (bill_bounds ..).1)).trans
      (le_add_of_nonneg_right (mul_nonneg (rate_pos ..).le (bill_bounds ..).1))
  have hs := q.pos
  field_simp at h1
  linarith only [h1]

theorem Rich.drop :
    oneHit p.N p.e (Gauss.push w p.i (-ρ)) - oneHit p.N p.e p.i ≤ p.size * (δ/4) := by
  have h1 := ((q.focus.band (-ρ)).first (p.mixture q.L) (score_meas _)).2
  have h2 := (q.focus.original.first (p.mixture q.L) (score_meas _)).1
  have hl : wobble η (-ρ) ≤ ρ/4 := by
    rw [wobble,abs_neg,abs_of_pos q.m.hr]
    linarith only [mul_le_mul_of_nonneg_left q.m.small q.eta.le,q.tiny]
  have h0 : 0 ≤ wobble η (-ρ) := mul_nonneg q.eta.le (by positivity)
  have h3 := q.m.vary _ ⟨p.scale_bounds.1.le,p.scale_bounds.2⟩ _ q.bound
    (level p.i w+ -ρ-wobble η (-ρ)) (level p.i w+η)
    (abs_le.mpr ⟨by linarith only [hl,h0,q.m.hr],by linarith only [h0,q.m.hr]⟩)
    (abs_le.mpr ⟨by linarith only [q.m.hr,q.eta],by linarith only [q.tiny,q.m.hr]⟩)
  have h4 := mul_le_mul_of_nonneg_left h3 p.nonneg
  rw [←mass_eval] at h1 h2
  rw [mul_sub] at h4
  exact (sub_le_sub h1 h2).trans h4

end BOne.Cell
