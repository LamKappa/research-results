import BOne.CellSqueeze
import BOne.CellSides

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Integrals may use different spaces at each index. Convergence
is deduced from one-dimensional bounds on either side. -/
open Planar Gauss Real Tilt MeasureTheory
variable {K : Type} [Field K] {δ ρ C η ε : ℝ}
variable (D : Series K δ ρ C ε) {v : Profile}
variable {x y η₁ η₂ : ℕ → ℝ} {s t : ℝ}
  {i j : ∀ n, (D.p n).E}

def Tracks (i : ∀ n, (D.p n).E) (x η₁ : ℕ → ℝ) :=
  ∀ n, Band (bias (D.p n).N (D.p n).e) (rescale (D.p n).E) (score (i n)) (x n) (η₁ n)

theorem Series.mix (n : ℕ) :
    Mixture (bias (D.p n).N (D.p n).e) (D.photos n).d (rescale (D.p n).E) :=
  (D.p n).mixture (D.valid n).L

theorem Series.size (n : ℕ) : (D.p n).size =
    (bias (D.p n).N (D.p n).e).real Set.univ := mass_eval _ _

variable (h : Follows D.photos v) (hi : Tracks D i x η₁)
  (hx : Approaches x s) (hη : Approaches η₁ 0)
include h hi hx hη

theorem Tracks.one :
    Approaches (fun n => oneHit (D.p n).N (D.p n).e (i n) / (D.p n).size)
      (solo v.d s) := by
  have h1 := limit_solo h.d (limit_offset hx hη).1
  have h2 := limit_solo h.d (limit_offset hx hη).2
  refine squeeze ?_ h1 h2
  intro n
  have hb := (hi n).first (D.mix n) (score_meas _)
  rw [←D.size] at hb
  exact divide_pair (D.valid n).pos hb

theorem Tracks.bill :
    Approaches (fun n => Cell.bill (D.p n).N (D.p n).e (i n) / (D.p n).size)
      (kernel v.d (s^2)) := by
  have h1 := limit_kernel h.d (limit_abs hx hη).1
  have h2 := limit_kernel h.d (limit_abs hx hη).2
  rw [sq_abs] at h1 h2
  refine squeeze ?_ h1 h2
  intro n
  have hb := (hi n).bill (D.mix n) (score_meas _)
  rw [←D.size] at hb
  exact divide_pair (D.valid n).pos hb

theorem Tracks.both (hj : Tracks D j y η₂) (hy : Approaches y t) (hη' : Approaches η₂ 0)
    {a : ℕ → ℝ} {b : ℝ} (ha : Approaches a b) (hh : ∀ n, a n ∈ Set.Icc (0:ℝ) π) :
    Approaches (fun n => twoHit (D.p n).N (D.p n).e (i n) (j n) (a n) / (D.p n).size)
      (jointTail v.d s t b) := by
  have h1 := limit_joint h.d (limit_offset hx hη).1 (limit_offset hy hη').1 ha
  have h2 := limit_joint h.d (limit_offset hx hη).2 (limit_offset hy hη').2 ha
  refine squeeze ?_ h1 h2
  intro n
  have hb := (hi n).joint (hj n) (D.mix n) (score_meas _) (score_meas _) (hh n)
  rw [←D.size] at hb
  exact divide_pair (D.valid n).pos hb

omit h hi hx hη in
theorem Series.pivot :
    Tracks D (fun n => (D.p n).i) (fun n => (D.photos n).x) D.η :=
  fun n => (D.valid n).focus.original

omit h hi hx hη in
theorem Series.first (u : ℝ) :
    Tracks D (fun n => Gauss.push (D.w n) (D.p n).j u)
      (fun n => (D.photos n).y+u) (fun n => wobble (D.η n) u) :=
  fun n => (D.valid n).focus.cycle.band u

omit h hi hx hη in
theorem Series.second (u : ℝ) :
    Tracks D (fun n => Gauss.push (D.w n) (D.p n).k u)
      (fun n => (D.photos n).z+u) (fun n => wobble (D.η n) u) :=
  fun n => (D.valid n).focus.cycle.cycle.band u

end BOne.Cell
