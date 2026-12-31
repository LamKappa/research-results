import BOne.CellHeight

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! A fixed deficit also rules out a nearly coincident pair.
This yields a uniform upper bound on all supplementary angles. -/
open Planar Gauss Real Tilt MeasureTheory
variable {K : Type} [Field K] (p : Sample K) {δ ε η : ℝ} {ρ C : ℝ} 
variable {p} {w : p.E}
theorem joint_symm (a x y : ℝ) : jointProb a x y=jointProb a y x := by
  rw [←joint_law unit0 (unit a) (pair_dot a) x y,
    ←joint_law (unit a) unit0 ((real_inner_comm ..).trans (pair_dot a)) y x]
  simp only [mul_comm]

theorem twoHit_symm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (N : Finset E) (e i j : E) (a : ℝ) :
    twoHit N e i j a=twoHit N e j i a := by
  exact integral_congr_ae (Eventually.of_forall fun _ => joint_symm ..)

variable (q : Rich p w δ ρ C η ε)
include q

theorem Rich.overlap {j : p.E} (h : level j w ≤ level p.i w)
    (b : Band (bias p.N p.e) (rescale p.E) (score j) (level j w) η) :
    oneHit p.N p.e p.i - twoHit p.N p.e p.i j π ≤ p.size*(δ/4) := by
  let X := level p.i w
  have h1 := (q.focus.original.first (p.mixture q.L) (score_meas _)).2
  have h2 : (bias p.N p.e).real Set.univ * solo p.scale (X+η) ≤ twoHit p.N p.e p.i j π := by
    rw [←(p.mixture q.L).single]
    apply integral_mono_ae (single_int ((p.mixture q.L).meas.mul_const _))
      (double_int measurable_const (score_meas _) (score_meas _))
    filter_upwards [q.focus.original,b] with g h' k
    rw [←pair_endpoint_pi]
    exact joint_anti π (band_order h').2 ((band_order k).2.trans
      (mul_le_mul_of_nonneg_left (add_le_add_left h _) ((p.mixture q.L).nn g)))
  have h3 := q.m.vary _ ⟨p.scale_bounds.1.le,p.scale_bounds.2⟩ _ q.bound
    (X-η) (X+η) (by unfold X;rw [abs_le];constructor <;> linarith only [q.m.hr,q.eta,q.tiny])
    (by unfold X;rw [abs_le];constructor <;> linarith only [q.m.hr,q.eta,q.tiny])
  have h4 := mul_le_mul_of_nonneg_left h3 p.nonneg
  rw [←mass_eval] at h1 h2
  rw [mul_sub] at h4
  exact (sub_le_sub h1 h2).trans h4

theorem Rich.gap : Tilt.interior p.r p.s p.t ≤ π - δ/2 := by
  let a := Tilt.interior p.r p.s p.t
  let v := twoHit p.N p.e p.j p.k a
  have hu : min (oneHit p.N p.e p.j) (oneHit p.N p.e p.k) - twoHit p.N p.e p.j p.k π ≤
      p.size*(δ/4) := by
    rcases le_total (level p.k w) (level p.j w) with h|h
    · exact (sub_le_sub (min_le_left ..) le_rfl).trans
        (q.cycle.overlap (j:=p.k) h q.cycle.cycle.focus.original)
    rw [twoHit_symm]
    exact (sub_le_sub (min_le_right ..) le_rfl).trans
      (q.cycle.cycle.overlap (j:=p.j) h q.cycle.focus.original)
  have hj : δ*p.size < oneHit p.N p.e p.j - v := by
    have h := q.cycle.raw.trans_le (p.d.cycle.deficit_lower q.fl p.N p.e p.j p.k p.i)
    exact h.trans_le (sub_le_sub (sub_le_self _ (twoHit_nn ..)) le_rfl)
  have hk : δ*p.size < oneHit p.N p.e p.k - v := by
    have h := q.cycle.cycle.raw.trans_le
      (p.d.cycle.cycle.deficit_lower q.fl p.N p.e p.k p.i p.j)
    exact h.trans_le (sub_le_self _ (twoHit_nn ..))
  have hm : δ*p.size < min (oneHit p.N p.e p.j) (oneHit p.N p.e p.k) - v := by
    exact lt_sub_iff_add_lt.mpr (lt_min (lt_sub_iff_add_lt.mp hj) (lt_sub_iff_add_lt.mp hk))
  have hb := (abs_le.mp (twoHit_bound p.N p.e p.j p.k
    (show π ∈ Set.Icc (0:ℝ) π from ⟨pi_pos.le,le_rfl⟩) p.d.triangle.ha)).2
  rw [abs_of_nonneg (sub_nonneg.mpr p.d.triangle.ha.2)] at hb
  have hπ := mul_le_of_le_one_left (sub_nonneg.mpr p.d.triangle.ha.2)
    (inv_le_one_of_one_le₀ (by linarith only [Real.two_le_pi] : 1 ≤ 2*π))
  have hl := hb.trans (mul_le_mul_of_nonneg_left hπ p.nonneg)
  apply le_of_mul_le_mul_right _ q.pos
  change _ ≤ p.size*(π-a) at hl
  unfold v a at hm
  unfold a at hl
  linarith only [hm,hu,hl,mul_pos q.m.hd q.pos]

end BOne.Cell
