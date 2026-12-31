import BOne.ConeInsert
import BOne.PressBase

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 700000
open scoped Classical Topology
namespace BOne.Radial
open OAI.LinearAlgebra.MatrixExponent Spectral OAI.HyperbolicObstruction Word3 Filter Finset

/-! Rooted prices at inverse radii and arbitrary strictly positive
fee vectors. All statements refer to the same cone and atlas. -/
open Rectangle.Multi Press
variable {K X I : Type} [Field K] [MetricSpace X] [Fintype I] [DecidableEq I]
  (T : ConeData X) (A : Prices.Atlas K X) (x : I → X)

def feeSites (s : I → ℝ) (i : I) := T.scale (s i)⁻¹ (x i)
def marks := univ.image (sites T.vertex x)
def rate := A.price (sites T.vertex x) 2
def values (s : I → ℝ) := rate T A (feeSites T x s)

omit [DecidableEq I] in
theorem root_mem : T.vertex ∈ marks T x := mem_image_of_mem _ (mem_univ none)
omit [DecidableEq I] in
theorem tip_mem (i : I) : x i ∈ marks T x := mem_image_of_mem _ (mem_univ (some i))
omit [DecidableEq I] in
theorem mem_marks {z : X} : z ∈ marks T x ↔ z=T.vertex ∨ ∃ i, z=x i := by
  constructor
  · intro h
    obtain ⟨_ | i,_,rfl⟩ := mem_image.mp h
    · exact .inl rfl
    exact .inr ⟨i,rfl⟩
  rintro (rfl|⟨i,rfl⟩)
  · exact root_mem T x
  exact tip_mem T x i

theorem cost_marks : Diagonal.cost A (marks T x) = rate T A x :=
  Diagonal.diagonal A _

def Live := ∃ i, 0 < dist T.vertex (x i)

theorem Live.pos (h : Live T x) : 0 < rate T A x := by
  obtain ⟨i,hi⟩ := h
  rw [←cost_marks]
  have he : ({T.vertex,x i}:Finset X) ⊆ marks T x := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨root_mem T x,tip_mem T x i⟩
  rw [←Diagonal.pair A] at hi
  exact hi.trans_le (Diagonal.mono_cost A he)

omit [Fintype I] [DecidableEq I] in
theorem Live.shift (h : Live T x) {s : I → ℝ} (hs : Pos s) : Live T (feeSites T x s) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i,?_⟩
  rw [feeSites,length T (inv_nonneg.mpr (hs i).le)]
  exact mul_pos (inv_pos.mpr (hs i)) hi

omit [Fintype I] [DecidableEq I] in
theorem Live.scale (h : Live T x) {r : ℝ} (hr : 0 < r) : Live T (T.scale r ∘ x) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i,?_⟩
  rw [Function.comp_apply,length T hr.le]
  exact mul_pos hr hi

theorem rate_scale (h : Homogeneous T A) {r : ℝ} (hr : 0 < r) :
    rate T A (T.scale r ∘ x) = r*rate T A x := by
  have eq : sites T.vertex (T.scale r ∘ x) = T.scale r ∘ sites T.vertex x := by
    funext i
    cases i with
    | none => exact (T.scale_vertex hr.le).symm
    | some _ => rfl
  rw [rate,eq,h _ _ r hr]
  rfl

theorem rate_continuous : Continuous (rate T A (I:=I)) := by
  have lip : LipschitzWith (Fintype.card (Option I)) (fun v : Option I → X => A.price v 2) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Real.dist_eq,NNReal.coe_natCast]
    apply (A.label_move a b).trans
    simpa [mul_comm] using sum_le_sum (s:=univ)
      (fun i _ => show dist (a i) (b i) ≤ dist a b from dist_le_pi_dist a b i)
  have hc : Continuous (fun y : I → X => sites T.vertex y) := by
    apply continuous_pi
    rintro (_ | i)
    · exact continuous_const
    exact continuous_apply i
  exact lip.continuous.comp hc

end BOne.Radial
