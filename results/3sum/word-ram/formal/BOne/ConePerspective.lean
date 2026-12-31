import BOne.ConeCovered
import BOne.GainReciprocal

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 700000
open scoped Classical Topology
namespace BOne.Radial
open OAI.LinearAlgebra.MatrixExponent Spectral OAI.HyperbolicObstruction Word3 Filter Finset

/-! Scaling of radial slopes and the projective change of spectator
inverse radii. -/
open Press Filtration Gain
variable {K X I : Type} [Field K] [MetricSpace X] [Fintype I] [DecidableEq I]
  (T : ConeData X) (A : Prices.Atlas K X) (x : X) (y : I → X)
  (hom : Homogeneous T A) (hx : dist T.vertex x=1)
  {a b : I → ℝ} {p q t : ℝ}

def width (a : I → ℝ) (p : ℝ) := fun i => a i / p

omit [Fintype I] [DecidableEq I] in
theorem positive_width (ha : Press.Pos a) (hp : 0 < p) :
    Press.Pos (width a p) := fun i => div_pos (ha i) hp

include hom
theorem rescale (ha : Press.Pos a) (hp : 0 < p) (ht : 0 ≤ t) :
    full T A x (feeSites T y (width a p)) (p*t) =
      p*full T A x (feeSites T y a) t := by
  rw [full,full,←rate_scale T A _ hom hp]
  congr 1
  funext i
  cases i with
  | none =>
    exact (T.scale_mul hp.le ht x).symm
  | some i =>
    change T.scale (a i/p)⁻¹ (y i) = T.scale p (T.scale (a i)⁻¹ (y i))
    rw [T.scale_mul hp.le (inv_nonneg.mpr (ha i).le),inv_div,div_eq_mul_inv]

include hx
theorem slope_scale (ha : Press.Pos a) (hp : 0 < p) :
    slopeR (full T A x (feeSites T y a)) p⁻¹ =
      slopeR (full T A x (feeSites T y (width a p))) 1 := by
  have h := (leg T A x (feeSites T y a) hx).limit (inv_pos.mpr hp).le
  have g := (leg T A x (feeSites T y (width a p)) hx).limit zero_le_one
  apply tendsto_nhds_unique_of_eventuallyEq h (g.comp (positive_scale hp))
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr : 0 < r := hr
  simp only [Function.comp_apply,sec]
  have h0 := rescale T A x y hom ha hp (inv_pos.mpr hp).le
  rw [mul_inv_cancel₀ hp.ne'] at h0
  have h1 := rescale T A x y hom ha hp (show 0 ≤ p⁻¹+r by positivity)
  rw [mul_add,mul_inv_cancel₀ hp.ne'] at h1
  rw [h1,h0]
  field_simp

def frac (p q t : ℝ) := t*q/mix p q t

omit hom hx in
theorem frac_good (hp : 0 < p) (hq : 0 < q) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    frac p q t ∈ Set.Icc (0:ℝ) 1 := by
  have h := mix_pos hp hq ht
  refine ⟨div_nonneg (mul_nonneg ht.1 hq.le) h.le,(div_le_one h).mpr ?_⟩
  exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr ht.2) hp.le)

omit hom hx in
theorem split_fraction (hp : 0 < p) (hq : 0 < q) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (a b : ℝ) :
    mix (a/p) (b/q) (frac p q t) = mix a b t / mix p q t := by
  have h := mix_pos hp hq ht
  rw [mix,frac]
  field_simp
  unfold mix
  ring

end BOne.Radial
