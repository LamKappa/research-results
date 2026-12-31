import BOne.PlanarTriangle
import BOne.LineEstimate
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 860000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Planar
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Line Filter WithLp

open Circle

abbrev Product (E : Type) := WithLp 2 (E × Plane)
def join {E : Type} (p : E) (q : Plane) : Product E := toLp 2 (p,q)
abbrev Space := Product ℝ
def pole : Space := join 1 0

theorem pole_unit : ‖pole‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [pole,join]

theorem norm_point (p : ℝ) (q : Plane) : ‖join p q‖^2 = p^2 + ‖q‖^2 := by
  simp [prod_norm_sq_eq_of_L2,join,Real.norm_eq_abs]

theorem pair_point (p r : ℝ) (q s : Plane) :
    ⟪join p q,join r s⟫ = p*r+⟪q,s⟫ := by
  simp [join,WithLp.prod_inner_apply,mul_comm]

theorem coord (p : ℝ) (q : Plane) : ⟪pole,join p q⟫ = p := by
  rw [pole,pair_point,one_mul,inner_zero_left,add_zero]

variable {u v w : Plane} {a b c i j k : ℝ}

theorem inner_scaled (e : a • u+b • v+c • w=0) :
    2*b*c*⟪v,w⟫ = a^2*‖u‖^2 - b^2*‖v‖^2-c^2*‖w‖^2 := by
  have h : b • v+c • w= -(a • u) := eq_neg_of_add_eq_zero_right
    (by rw [←add_assoc,e])
  have hh := congrArg (fun x => ‖x‖^2) h
  simp only [norm_add_sq_real,norm_neg,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_left,real_inner_smul_right] at hh
  linarith only [hh]

theorem projected (e : a • u+b • v+c • w=0) (hb : 0 < b) (hc : 0 < c)
    (h1 : ‖u‖^2=1-i^2) (h2 : ‖v‖^2=1-j^2) (h3 : ‖w‖^2=1-k^2)
    (s t : ℝ) :
    dist (s • join j v) (t • join k w) =
      Circle.chord (Line.slope a b c i j k) s t := by
  have hh := inner_scaled e
  rw [h1,h2,h3] at hh
  have he : Line.slope a b c i j k = -(j*k+⟪v,w⟫) := by
    rw [Line.slope]
    field_simp
    linarith only [hh]
  have hd : dist (s • join j v) (t • join k w)^2 =
      s^2+t^2+2*Line.slope a b c i j k*s*t := by
    rw [he,dist_eq_norm,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,pair_point,
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs,
      norm_point,norm_point,h2,h3]
    ring
  rw [Circle.chord,←hd,Real.sqrt_sq dist_nonneg]

theorem triangle (e : a • u+b • v+c • w=0) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : ‖u‖^2=1-i^2) (h2 : ‖v‖^2=1-j^2) (h3 : ‖w‖^2=1-k^2)
    (r s t : ℝ) :
    Line.envelope a b c i j k r s t =
      (dist (r • join i u) (s • join j v) + dist (s • join j v) (t • join k w) +
       dist (t • join k w) (r • join i u))/2 := by
  have er : b • v+c • w+a • u=0 := by rw [add_comm _ (a • u),←add_assoc,e]
  have es : c • w+a • u+b • v=0 := by rw [add_comm _ (b • v),←add_assoc,er]
  rw [Line.envelope,projected e hb hc h1 h2 h3,projected er hc ha h2 h3 h1,
    projected es ha hb h3 h1 h2]
  ring

end BOne.Planar
