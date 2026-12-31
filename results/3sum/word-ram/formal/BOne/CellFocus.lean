import BOne.CellRefine

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

open Planar Gauss Real Tilt MeasureTheory
variable {K : Type} [Field K] (p : Sample K) {δ ε η : ℝ}

structure Focus (p : Sample K) (w : p.E) (η : ℝ) : Prop where
  good : p.good
  unit : ‖w‖=1
  neg : -w ∈ p.N
  axis : -p.e ∈ p.N
  near : ∀ x : p.E, ‖x‖=1 → (∀ n ∈ p.N, ⟪x,n⟫ ≤ 0) →
    |⟪x,w⟫-1| < η ∧ |level p.i x-level p.i w| < η ∧
      |level p.j x-level p.j w| < η ∧ |level p.k x-level p.k w| < η

variable {p}

theorem Focus.cycle {w : p.E} (h : Focus p w η) : Focus p.cycle w η := by
  refine ⟨h.good,h.unit,h.neg,h.axis,?_⟩
  intro x hx hn
  obtain ⟨h0,h1,h2,h3⟩ := h.near x hx hn
  exact ⟨h0,h2,h3,h1⟩

theorem Focus.almost {w : p.E} (h : Focus p w η) :
    ∀ᵐ g ∂bias p.N p.e, g ≠ 0 ∧ |⟪ray g,w⟫-1| < η ∧
      |level p.i (ray g)-level p.i w| < η ∧ |level p.j (ray g)-level p.j w| < η ∧
      |level p.k (ray g)-level p.k w| < η := by
  filter_upwards [bias_support p.N p.e] with g hg
  have h0 : g ≠ 0 := by intro h;simpa [h] using hg.2
  refine ⟨h0,h.near _ (ray_norm h0) ?_⟩
  intro n hn
  rw [ray,real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hg.1 _ hn)

theorem inner_gap {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w : E} (hw : ‖w‖=1) (x : E) : |⟪x,w⟫-1| ≤ dist x w := by
  have h := abs_real_inner_le_norm (x-w) w
  rwa [inner_sub_left,real_inner_self_eq_norm_sq,hw,one_pow,mul_one,←dist_eq_norm] at h

theorem focus_exists (fl : Flat K) (hε : 0 ≤ ε) (h : δ * p.size < p.value ε)
    (hη : 0 < η) (hη' : η ≤ 1) :
    ∃ q : Sample K, δ * q.size < q.value ε ∧ ∃ w : q.E, Focus q w η := by
  obtain ⟨N,hN,ho⟩ := p.precise h hη
  have hw0 : ∃ w : p.E, ‖w‖=1 ∧ ∀ n ∈ N, ⟪w,n⟫ ≤ 0 :=
    (p.part N).direction ((p.part N).profitable fl hε hN)
  obtain ⟨w,hw,hw'⟩ := hw0
  have near (x : p.E) (hx : ‖x‖=1) (hn : ∀ n ∈ N, ⟪x,n⟫ ≤ 0) :
      |⟪x,w⟫-1| < η ∧ |level p.i x-level p.i w| < η ∧
      |level p.j x-level p.j w| < η ∧ |level p.k x-level p.k w| < η := by
    have hv := ho x w hx hw hn hw'
    simp only [Gauss.oscillation,max_lt_iff] at hv
    exact ⟨(inner_gap hw x).trans_lt hv.1,hv.2⟩
  have hnw : ∀ᵐ g ∂bias N p.e, 0 < ⟪g,w⟫ := by
    filter_upwards [bias_support N p.e] with g hg
    have h0 : g ≠ 0 := by intro h;simpa [h] using hg.2
    have hr (n : p.E) (hn : n ∈ N) : ⟪ray g,n⟫ ≤ 0 := by
      rw [ray,real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hg.1 _ hn)
    have hl := (abs_lt.mp (near (ray g) (ray_norm h0) hr).1).1
    rw [ray,real_inner_smul_left] at hl
    exact pos_of_mul_pos_right (by linarith : 0 < ‖g‖⁻¹ * ⟪g,w⟫) (by positivity)
  have h1 := (p.part N).add_sign fl hε hN w (norm_ne_zero_iff.mp (hw.trans_ne one_ne_zero)) hnw
  let q := p.part (insert (-w) N)
  have he : q.e ≠ 0 := norm_ne_zero_iff.mp (q.he.trans_ne one_ne_zero)
  have h2 := q.add_sign fl hε h1 q.e he ((bias_support q.N q.e).mono fun _ hg => hg.2)
  refine ⟨_,h2,w,Sample.profitable _ fl hε h2,hw,mem_insert_of_mem (mem_insert_self ..),
    mem_insert_self ..,?_⟩
  exact fun x hx h => near x hx (fun n hn => h n (mem_insert_of_mem (mem_insert_of_mem hn)))

end BOne.Cell
