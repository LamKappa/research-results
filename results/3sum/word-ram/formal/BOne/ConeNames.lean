import BOne.ConeMarks
import BOne.ConeTrajectory

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 700000
open scoped Classical Topology
namespace BOne.Radial
open OAI.LinearAlgebra.MatrixExponent Spectral OAI.HyperbolicObstruction Word3 Filter Finset

/-! Exact units for the two auxiliary fees and the common offset.
No maximum over independent placements occurs. -/
open Press Gain Filtration
variable {I : Type} {h d v : ℝ} {a b : I → ℝ}

def tag (a b : I → ℝ) (h d : ℝ) : Option (Option I) → ℝ
  | none => 1+h*d
  | some none => (1+h)⁻¹
  | some (some i) => b i / a i

theorem tag_pos (ha : Press.Pos a) (hb : Press.Pos b) (hh : 0 < h) (hd : 0 ≤ d) :
    Press.Pos (tag a b h d) := by
  rintro (_ | (_ | i))
  · change 0 < 1+h*d
    positivity
  · change 0 < (1+h)⁻¹
    positivity
  exact div_pos (hb i) (ha i)

theorem tag_mid (a b : I → ℝ) (h d : ℝ) :
    blend (tag a b h 0) (tag a b h d) (1/2) = tag a b h (d/2) := by
  funext i
  rcases i with _|(_|i) <;> simp only [tag,blend] <;>ring

theorem identities (hh : 0 < h) (hd : 0 ≤ d) (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    (1+h*d + offset v)⁻¹*(1+h) = v*moving h (d*v) ∧
    ((1+h)⁻¹ + offset v)⁻¹ = v*seat h v := by
  have h0 := hv.1
  have h1 := sub_pos.mpr hv.2
  have e1 : 1+h*d + offset v = (1+h*(d*v))/v := by rw [offset];field_simp;ring
  have e2 : (1+h)⁻¹+offset v = (1+h*(1-v))/(v*(1+h)) := by rw [offset];field_simp;ring
  rw [e1,e2,moving,seat]
  constructor <;> field_simp

theorem reciprocal {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    (y/x + offset v)⁻¹ * x⁻¹ = v*((1-v)*x+v*y)⁻¹ := by
  have vp := hv.1
  have h1 := sub_pos.mpr hv.2
  have e : y/x+offset v = ((1-v)*x+v*y)/(v*x) := by unfold offset;field_simp;ring
  rw [e]
  field_simp

variable {K X : Type} [Field K] [MetricSpace X]
  (T : ConeData X) (A : Prices.Atlas K X) (x : X) (y : I → X)

theorem reshape (ha : Press.Pos a) (hb : Press.Pos b) (hh : 0 < h) (hd : 0 ≤ d)
    (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    feeSites T (long T x y a h) (shift (tag a b h d) (offset v)) =
      T.scale v ∘ both T x (feeSites T y (blend a b v)) (moving h (d*v)) (seat h v) := by
  obtain ⟨hL,hR⟩ := identities hh hd hv
  have ho := offset_pos hv
  have ht := hv.1
  have ht' := sub_pos.mpr hv.2
  funext i
  rcases i with _ | (_ | i)
  · change T.scale (1+h*d+offset v)⁻¹ (T.scale (1+h) x) =
      T.scale v (T.scale (moving h (d*v)) x)
    rw [T.scale_mul (by positivity) (by positivity),T.scale_mul ht.le
      (by unfold moving;positivity),hL]
  · change T.scale ((1+h)⁻¹+offset v)⁻¹ (T.scale 1 x) =
      T.scale v (T.scale (seat h v) x)
    rw [T.scale_one,T.scale_mul ht.le (by unfold seat;positivity),hR]
  change T.scale (b i/a i+offset v)⁻¹ (T.scale (a i)⁻¹ (y i)) =
    T.scale v (T.scale ((1-v)*a i+v*b i)⁻¹ (y i))
  have := ha i
  have := hb i
  rw [T.scale_mul (by positivity) (by positivity),T.scale_mul ht.le (by positivity),
    reciprocal (ha i) (hb i) hv]

variable [Fintype I] [DecidableEq I]
theorem placed (hom : Homogeneous T A) (ha : Press.Pos a) (hb : Press.Pos b)
    (hh : 0 < h) (hd : 0 ≤ d) (hv : v ∈ Set.Ioo (0:ℝ) 1) :
    values T A (long T x y a h) (shift (tag a b h d) (offset v)) =
      v * sweep T A x y a b v (Gain.reach h v (d*v)) := by
  have h0 := hv.1
  have h1 := sub_pos.mpr hv.2
  rw [values,reshape T x y ha hb hh hd hv,rate_scale T A _ hom h0,
    both_cost T A _ _ (by unfold moving;positivity) (by unfold seat;positivity),
    max_comm,sweep,Gain.reach]

end BOne.Radial
