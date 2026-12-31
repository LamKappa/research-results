import BOne.CellChange
import BOne.AxisLevels

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Two independently shifted spectators. A common initial shift
makes both fee coordinates nonnegative, even when the requested
changes have opposite signs. -/
open Planar Gauss Real Tilt MeasureTheory
variable {K : Type} [Field K] (p : Sample K) {δ ε η : ℝ}
open Filtration

def offsets (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R u v : ℝ) (b : Bool) : ℝ := ((if b then u else v)+R)*√(dim E)

def Sample.start (w : p.E) (R : ℝ) (b : Bool) :=
  if b then p.H.place p.M.cat (Gauss.push w p.j (-R)) p.y
  else p.H.place p.M.cat (Gauss.push w p.k (-R)) p.z

def Sample.shifted (w : p.E) (u v : ℝ) :=
  realThree p.M.cat p.M.A p.H p.N p.e p.x p.y p.z p.i
    (Gauss.push w p.j u) (Gauss.push w p.k v)

def Sample.actualPair (w : p.E) (u v : ℝ) :=
  twoMiss p.N p.e (Gauss.push w p.j u) (Gauss.push w p.k v)
    (Tilt.opposite (p.M.T.pairing p.y p.z))

def Sample.gain (w : p.E) (u v : ℝ) := p.actualPair w u v - p.shifted w u v

theorem blend_zero (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R u v : ℝ) :
    blend (offsets E R u v) (offsets E R (-u) (-v)) (1/2) = offsets E R 0 0 := by
  funext i
  cases i <;> simp [blend,offsets] <;> ring

theorem offsets_pos (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R u v : ℝ} (hu : 0 ≤ u+R) (hv : 0 ≤ v+R) : 0 ≤ offsets E R u v := by
  intro b
  exact mul_nonneg (by split <;> assumption) (sqrt_nonneg _)

theorem Sample.pair_move (w : p.E) {R u v : ℝ} (hu : 0 ≤ u+R) (hv : 0 ≤ v+R) :
    move p.M.T p.M.cat (base p.H p.N) (p.H.emb (-w)) (p.start w R) (offsets p.E R u v) =
      base p.H p.N ∪ {p.H.place p.M.cat (Gauss.push w p.j u) p.y,
        p.H.place p.M.cat (Gauss.push w p.k v) p.z} := by
  unfold move
  congr 1
  ext t
  simp only [mem_image,mem_univ,true_and,Bool.exists_bool,start,offsets,
    Bool.false_eq_true,ite_false,ite_true,Frame.shift_move p.M p.H _ _ _ hu,
    Frame.shift_move p.M p.H _ _ _ hv,mem_insert,mem_singleton]
  tauto

theorem Sample.gain_move (fl : Flat K) (w : p.E) {R u v : ℝ}
    (hu : 0 ≤ u+R) (hv : 0 ≤ v+R) :
    charge_gain p.M.T p.M.A
      (move p.M.T p.M.cat (base p.H p.N) (p.H.emb (-w)) (p.start w R)
        (offsets p.E R u v)) (p.H.emb p.e) (p.H.place p.M.cat p.i p.x) = p.gain w u v := by
  rw [p.pair_move w hu hv,charge_gain,gain,actualPair,
    ←real_two fl _ _ _ _ p.d.hy p.d.hz p.d.ey p.d.ez,shifted,realThree,probe,probe]
  simp only [union_insert]

theorem Focus.gain {p : Sample K} {w : p.E} (h : Focus p w η) (fl : Flat K) (u v : ℝ) :
    min (p.gain w u v) (p.gain w (-u) (-v)) ≤ p.gain w 0 0 := by
  let R := |u|+|v|
  have hr : 0 ≤ 0+R := by unfold R;positivity
  have h1 : 0 ≤ u+R := by unfold R;linarith only [neg_le_abs u,abs_nonneg v]
  have h2 : 0 ≤ v+R := by unfold R;linarith only [neg_le_abs v,abs_nonneg u]
  have h3 : 0 ≤ -u+R := by unfold R;linarith only [le_abs_self u,abs_nonneg v]
  have h4 : 0 ≤ -v+R := by unfold R;linarith only [le_abs_self v,abs_nonneg u]
  have hn : p.H.emb (-w) ∈ base p.H p.N :=
    mem_insert_of_mem (mem_image_of_mem _ h.neg)
  have he : p.H.emb (-p.e) ∈ base p.H p.N :=
    mem_insert_of_mem (mem_image_of_mem _ h.axis)
  have b := levels p.M.cat p.M.A p.M.hom p.M.disc p.M.gains (p.H.neg w) (p.H.neg p.e)
    hn he (mem_insert_self ..) (p.start w R) (p.H.place p.M.cat p.i p.x)
    (offsets_pos p.E h1 h2) (offsets_pos p.E h3 h4) (v:=1/2) (by norm_num)
  rwa [blend_zero,p.gain_move fl w h1 h2,p.gain_move fl w h3 h4,p.gain_move fl w hr hr] at b

end BOne.Cell
