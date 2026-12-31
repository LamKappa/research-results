import BOne.ConeSegments

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 700000
open scoped Classical Topology
namespace BOne.Radial
open OAI.LinearAlgebra.MatrixExponent Spectral OAI.HyperbolicObstruction Word3 Filter Finset

/-! Two copies on the same ray. The second copy participates in
the diagonal when both are present and covers the base upon deletion
of the longer copy. -/
open Press Gain Filtration
variable {K X I : Type} [Field K] [MetricSpace X] [Fintype I] [DecidableEq I]
  (T : ConeData X) (A : Prices.Atlas K X) (x : X) (y : I → X)

def both (q r : ℝ) : Option (Option I) → X :=
  single T x (single T x y r) q

omit [DecidableEq I] in
theorem both_marks (q r : ℝ) :
    marks T (both T x y q r) =
      insert (T.scale q x) (insert (T.scale r x) (marks T y)) := by
  rw [both,single_set,single_set]

theorem both_cost {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) :
    rate T A (both T x y q r) = full T A x y (max q r) := by
  rw [←cost_marks,both_marks,trim T A x y hq hr]

theorem base_marks (q r : ℝ) : baseMarks T (both T x y q r) none =
    marks T (single T x y r) := by
  ext u
  rw [base_mem,mem_marks]
  simp only [Option.exists,both,single,Option.elim_some,ne_eq,
    Option.some_ne_none,not_true_eq_false,false_and,not_false_eq_true,true_and,false_or]

theorem base_both (q r : ℝ) : baseCost T A (both T x y q r) none = full T A x y r := by
  rw [baseCost,base_marks,cost_marks,full]

variable {a b : I → ℝ} {h d : ℝ}
def long (a : I → ℝ) (h : ℝ) := both T x (feeSites T y a) (1+h) 1

omit [Fintype I] [DecidableEq I] in
theorem active (hx : dist T.vertex x=1) (a : I → ℝ) (h : ℝ) :
    Live T (long T x y a h) := by
  refine ⟨some none,?_⟩
  change 0 < dist T.vertex (T.scale 1 x)
  rw [T.scale_one,hx]
  exact one_pos

theorem base_long (hx : dist T.vertex x=1) (a : I → ℝ) (h : ℝ) :
    0 < baseCost T A (long T x y a h) none := by
  rw [long,base_both,full]
  apply Live.pos
  refine ⟨none,?_⟩
  change 0 < dist T.vertex (T.scale 1 x)
  rw [T.scale_one,hx]
  exact one_pos

theorem drop (a b : I → ℝ) (hh : 0 < h) :
    rate T A (long T x y a h) - baseCost T A (long T x y a h) none =
      g (sweep T A x y a b 0) h := by
  have e : blend a b 0=a := by ext;simp [blend]
  rw [long,both_cost _ _ _ _ (by positivity) zero_le_one,base_both,max_eq_left (by linarith),
    g,sweep,e]

end BOne.Radial
