import BOne.ConePerspective

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 700000
open scoped Classical Topology
namespace BOne.Radial
open OAI.LinearAlgebra.MatrixExponent Spectral OAI.HyperbolicObstruction Word3 Filter Finset

/-! Convexity in inverse radii plus a moving inverse pivot. -/
open Press Filtration Gain

theorem threshold_eq {p c t w : ℝ} (_hp : 0 < p) (hc : 0 < c) (ht : 0 < t) :
    t*p^2 ≤ c^2*w ↔ 1/((c/Real.sqrt t)/p)^2 ≤ w := by
  have h := Real.sqrt_pos.mpr ht
  rw [div_pow,div_pow,Real.sq_sqrt ht.le]
  field_simp

variable {K X I : Type} [Field K] [Infinite K] [MetricSpace X] [Fintype I] [DecidableEq I]
  (T : ConeData X) (A : Prices.Atlas K X) (x : X) (y : I → X)
  (hom : Homogeneous T A) (disc : Disciplined A) (hx : dist T.vertex x=1)
  {a b : I → ℝ} {v : ℝ}

include hom disc hx
theorem slope_mix (ha : Press.Pos a) (hb : Press.Pos b) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    MixSlope (full T A x (feeSites T y a)) (full T A x (feeSites T y b))
      (full T A x (feeSites T y (blend a b v))) v := by
  intro p q c e t hp hq hc he ht h₁ h₂
  have hf := frac_good hp hq hv
  have hpq := mix_pos hp hq hv
  have hce := mix_pos hc he hv
  have hu : Press.Pos (blend a b v) := blend_pos ha hb hv
  rw [threshold,slope_scale T A x y hom hx ha hp,threshold_eq hp hc ht] at h₁
  rw [threshold,slope_scale T A x y hom hx hb hq,threshold_eq hq he ht] at h₂
  rw [threshold,slope_scale T A x y hom hx hu hpq,threshold_eq hpq hce ht]
  have r := inverse_square T A x y hom disc hx (positive_width ha hp) (positive_width hb hq)
    (by positivity) (by positivity) h₁ h₂ hf
  have eq : blend (width a p) (width b q) (Radial.frac p q v) =
      width (blend a b v) (mix p q v) := funext (fun i => split_fraction hp hq hv (a i) (b i))
  rw [eq,split_fraction hp hq hv,show mix (c/Real.sqrt t) (e/Real.sqrt t) v =
    mix c e v/Real.sqrt t by unfold mix;ring] at r
  exact r

def profit (a : I → ℝ) (p : ℝ) := value (full T A x (feeSites T y a)) p

theorem convex_gain (ha : Press.Pos a) (hb : Press.Pos b) (hv : v ∈ Set.Icc (0:ℝ) 1)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hr : 0 < profit T A x y a p) (hs : 0 < profit T A x y b q) :
    0 < profit T A x y (blend a b v) (mix p q v) ∧
    (profit T A x y (blend a b v) (mix p q v))⁻¹ ≤
      mix (profit T A x y a p)⁻¹ (profit T A x y b q)⁻¹ v :=
  Gain.reciprocal (leg T A x _ hx) (leg T A x _ hx) (leg T A x _ hx)
    hv (slope_mix T A x y hom disc hx ha hb hv) hp hq hr hs

theorem quasi (ha : Press.Pos a) (hb : Press.Pos b) (hv : v ∈ Set.Icc (0:ℝ) 1)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    min (profit T A x y a p) (profit T A x y b q) ≤
      profit T A x y (blend a b v) (mix p q v) := by
  rcases le_or_gt (min (profit T A x y a p) (profit T A x y b q)) 0 with h|h
  · exact h.trans ((leg T A x _ hx).val_bounds (mix_pos hp hq hv)).1
  obtain ⟨hr,hs⟩ := lt_min_iff.mp h
  obtain ⟨hu,he⟩ := convex_gain T A x y hom disc hx ha hb hv hp hq hr hs
  exact sandwich hr hs hu hv he

end BOne.Radial
