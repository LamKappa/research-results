import BOne.CellSmall
import BOne.GaussSphere

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Finite sign refinement. The strict inequality is preserved
before division, and guarantees that the chosen child has mass. -/
open Planar Gauss Real Tilt MeasureTheory
variable {K : Type} [Field K] (p : Sample K) {δ ε η : ℝ}

theorem Sample.restrict (h : δ * p.size < p.value ε) (R : Finset p.E) :
    ∃ N : Finset p.E, p.N ⊆ N ∧ (∀ n ∈ R, n ≠ 0 → n ∈ N ∨ -n ∈ N) ∧
      δ * (p.part N).size < (p.part N).value ε := by
  induction R using Finset.induction_on with
  | empty => exact ⟨p.N,Subset.rfl,by simp,h⟩
  | @insert n R _ ih =>
    obtain ⟨N,hN,g,v⟩ := ih
    rcases eq_or_ne n 0 with rfl|hn
    · refine ⟨N,hN,?_,v⟩
      simpa only [forall_mem_insert,ne_eq,not_true_eq_false,false_implies,true_and] using g
    obtain ⟨U,hU,h1,h2⟩ := (p.part N).keep_side v n hn
    refine ⟨U,Subset.trans hN hU,?_,h2⟩
    intro m hm hne
    rcases mem_insert.mp hm with rfl|hm
    · exact h1
    exact (g m hm hne).imp (fun x => hU x) (fun x => hU x)

theorem Sample.add_sign (fl : Flat K) (hε : 0 ≤ ε) (h : δ * p.size < p.value ε)
    (n : p.E) (hn : n ≠ 0) (hs : ∀ᵐ g ∂bias p.N p.e, 0 < ⟪g,n⟫) :
    δ * (p.part (insert (-n) p.N)).size < (p.part (insert (-n) p.N)).value ε := by
  have h0 : (p.part (insert n p.N)).size = 0 :=
    mass_zero p.N p.e n (hs.mono fun _ hx => neg_lt_zero.mpr hx)
  have hi := (p.part (insert n p.N)).bounded fl hε
  rw [←p.split n hn,←p.split_size n hn,h0,zero_add] at h
  exact h.trans_le (add_le_of_nonpos_left (hi.trans_eq h0))

theorem Sample.law_nonzero (hp : p.good) : bias p.N p.e ≠ 0 := by
  intro h
  have h1 : 0 < (bias p.N p.e).real Set.univ := (mass_eval p.N p.e) ▸ (show 0 < mass p.N p.e from hp)
  simp [h] at h1

theorem Sample.direction (hp : p.good) :
    ∃ w : p.E, ‖w‖=1 ∧ ∀ n ∈ p.N, ⟪w,n⟫ ≤ 0 := by
  have := ae_neBot.mpr (p.law_nonzero hp)
  obtain ⟨g,hg,he⟩ := (bias_support p.N p.e).exists
  have hn : g ≠ 0 := by intro h;simp [h] at he
  exact ⟨ray g,ray_norm hn,fun n h => by
    rw [ray,real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hg n h)⟩

theorem Sample.precise (h : δ * p.size < p.value ε) (hη : 0 < η) :
    ∃ N : Finset p.E, δ * (p.part N).size < (p.part N).value ε ∧
      ∀ x y : p.E, ‖x‖=1 → ‖y‖=1 → (∀ n ∈ N, ⟪x,n⟫ ≤ 0) → (∀ n ∈ N, ⟪y,n⟫ ≤ 0) →
      oscillation p.i p.j p.k (x,y) < η := by
  obtain ⟨R,hR⟩ := finite_grid p.i p.j p.k hη
  obtain ⟨N,_,hn,hv⟩ := p.restrict h R
  refine ⟨N,hv,?_⟩
  intro x y hx hy h1 h2
  apply hR _ _ hx hy
  intro n hnn he
  have hne : n ≠ 0 := by intro h;simp [h] at he
  have h' := h2 _ ((hn n hnn hne).resolve_left (fun hm => he.not_ge (h1 n hm)))
  rwa [inner_neg_right,neg_nonpos] at h'

end BOne.Cell
