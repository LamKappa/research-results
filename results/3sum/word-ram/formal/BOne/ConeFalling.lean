import BOne.ConeWidths
import BOne.PressOrder
import Word3.GeomPrice

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 700000
open scoped Classical Topology
namespace BOne.Radial
open OAI.LinearAlgebra.MatrixExponent Spectral OAI.HyperbolicObstruction Word3 Filter Finset

/-! Submodularity for prices after radial contraction. We insert
shorter marks in both lists before taking their intersection. -/
open Press
variable {K X I : Type} [Field K] [MetricSpace X] [Fintype I] [DecidableEq I]
  (T : ConeData X) (A : Prices.Atlas K X) (x : I → X)

def Disciplined : Prop :=
  ∃ P : Geom.Price X, P.cost = Diagonal.cost A

theorem Disciplined.join (h : Disciplined A) {S U W : Finset X}
    (hW : W.Nonempty) (hS : ∀ z ∈ W, Reach S z) (hU : ∀ z ∈ W, Reach U z) :
    Diagonal.cost A (S∪U)+Diagonal.cost A W ≤ Diagonal.cost A S + Diagonal.cost A U := by
  obtain ⟨P,hP⟩ := h
  have hu := P.join (A:=S∪W) (B:=U∪W) hW subset_union_right subset_union_right
  rw [hP,absorb A hS,absorb A hU] at hu
  exact le_trans (add_le_add (Diagonal.mono_cost A
    (union_subset_union subset_union_left subset_union_left)) le_rfl) hu

omit [DecidableEq I] in
theorem reach {s t : I → ℝ} (hs : Pos s) (hle : s ≤ t)
    (z : X) (hz : z ∈ marks T (feeSites T x t)) : Reach (marks T (feeSites T x s)) z := by
  rcases (mem_marks _ _).mp hz with rfl|⟨i,rfl⟩
  · exact Reach.of_mem (root_mem T _)
  exact Reach.scaled T (root_mem T _) (tip_mem T _ i)
    (inv_pos.mpr (hs i)) (inv_pos.mpr ((hs i).trans_le (hle i))) (inv_anti₀ (hs i) (hle i))

theorem falling (h : Disciplined A) : Falling (values T A x) := by
  intro s t hs hle i hi u hu
  have hsu := pos_bump hs i hu.le
  have ht : Pos t := fun i => (hs i).trans_le (hle i)
  have he : t ≤ t+bump i u := by
    intro j
    exact le_add_of_nonneg_right (by unfold bump;split <;>simp [hu.le])
  have hh := Disciplined.join A h
    ⟨_,root_mem T (feeSites T x (t+bump i u))⟩
    (reach T x hsu (add_le_add_left hle _)) (reach T x ht he)
  have sub : marks T (feeSites T x s) ⊆
      marks T (feeSites T x (s+bump i u)) ∪ marks T (feeSites T x t) := by
    intro z hz
    rw [mem_union]
    rcases (mem_marks _ _).mp hz with rfl|⟨j,rfl⟩
    · exact .inl (root_mem T _)
    by_cases hj : j=i
    · subst j
      exact .inr (by
        have q : feeSites T x s i = feeSites T x t i := by rw [feeSites,feeSites,hi]
        rw [q]
        exact tip_mem T _ i)
    exact .inl (by
      have q : feeSites T x s j = feeSites T x (s+bump i u) j := by simp [feeSites,bump,hj]
      rw [q]
      exact tip_mem T _ j)
  unfold values
  simp only [←cost_marks]
  rw [add_comm]
  exact (add_le_add (Diagonal.mono_cost A sub) le_rfl).trans hh

end BOne.Radial
