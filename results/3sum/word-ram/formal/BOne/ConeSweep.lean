import BOne.ConeFee
import BOne.GainFill

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 700000
open scoped Classical Topology
namespace BOne.Radial
open OAI.LinearAlgebra.MatrixExponent Spectral OAI.HyperbolicObstruction Word3 Filter Finset

/-! One active ray and an arbitrary finite spectator list. -/
open Press
variable {K X I : Type} [Field K] [MetricSpace X] [Fintype I] [DecidableEq I]
  (T : ConeData X) (A : Prices.Atlas K X)

theorem scale_continuous (x : X) : ContinuousOn (fun r => T.scale r x) (Set.Ici 0) := by
  intro r hr
  rw [Metric.continuousWithinAt_iff]
  intro ε he
  refine ⟨ε/(dist T.vertex x+1),by positivity,?_⟩
  intro s hs hsr
  rw [apart T hs hr,←Real.dist_eq]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    dist_nonneg) ((lt_div_iff₀ (by positivity)).mp hsr)

variable (x : X) (y : I → X)
def single (r : ℝ) : Option I → X := fun i => i.elim (T.scale r x) y
def full (r : ℝ) := rate T A (single T x y r)

omit [DecidableEq I] in
theorem single_set (r : ℝ) :
    marks T (single T x y r) = insert (T.scale r x) (marks T y) := by
  ext a
  rw [mem_marks,mem_insert,mem_marks]
  simp only [Option.exists,single,Option.elim_none,Option.elim_some]
  tauto

theorem full_eq (r : ℝ) :
    full T A x y r = Diagonal.cost A (insert (T.scale r x) (marks T y)) := by
  rw [full,←cost_marks,single_set]

theorem full_zero :
    full T A x y 0 = rate T A y := by
  rw [full_eq,T.scale_zero,insert_eq_of_mem (root_mem T y),cost_marks]

theorem trim {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    Diagonal.cost A (insert (T.scale r x) (insert (T.scale s x) (marks T y))) =
      full T A x y (max r s) := by
  have h {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
      Diagonal.cost A (insert (T.scale a x) (insert (T.scale b x) (marks T y))) =
      Diagonal.cost A (insert (T.scale b x) (marks T y)) := by
    have hv : T.vertex ∈ insert (T.scale b x) (marks T y) := mem_insert_of_mem (root_mem T y)
    rcases ha.eq_or_lt with h|h
    · rw [←h,T.scale_zero,insert_eq_of_mem hv]
    have hb := h.trans_le hab
    have e := factor T h hb hab x
    exact insert_free A hv (mem_insert_self _ _) (div_nonneg ha hb.le) ((div_le_one hb).mpr hab)
      (T.scale a x) e.1 e.2
  rw [full_eq]
  rcases le_total r s with hle|hle
  · rw [max_eq_right hle,h hr hle]
  rw [max_eq_left hle,Finset.insert_comm,h hs hle]

theorem full_mono : MonotoneOn (full T A x y) (Set.Ici 0) := by
  intro r hr s hs hle
  conv_rhs => rw [←max_eq_right hle,←trim T A x y hr hs]
  rw [full_eq,Finset.insert_comm]
  exact Diagonal.mono_cost _ (Finset.subset_insert _ _)

theorem full_convex : ConvexOn ℝ (Set.Ici 0) (full T A x y) := by
  refine ⟨convex_Ici _,?_⟩
  intro r hr s hs a b ha hb hsum
  change 0 ≤ r at hr
  change 0 ≤ s at hs
  have hm := add_nonneg (mul_nonneg ha hr) (mul_nonneg hb hs)
  simp only [smul_eq_mul,full_eq]
  have he : 1-b=a := by linarith
  have hq := interpolate A (marks T y) (T.scale r x) (T.scale s x) (T.scale (a*r+b*s) x)
    hb (by linarith : b ≤ 1)
  rw [he] at hq
  apply hq
  · rw [apart T hr hm,apart T hr hs,show r-(a*r+b*s)=b*(r-s) by
      linear_combination -r*hsum,abs_mul,abs_of_nonneg hb,mul_assoc]
  rw [apart T hm hs,apart T hr hs,show a*r+b*s-s=a*(r-s) by
    linear_combination s*hsum,abs_mul,abs_of_nonneg ha,mul_assoc]

end BOne.Radial
