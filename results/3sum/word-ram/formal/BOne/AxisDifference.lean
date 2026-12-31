import BOne.AxisSecant

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Spectral Word3 Filter Finset Radial

open Gain
variable {X K : Type} [MetricSpace X] [Field K]
    {T : ConeData X} (h : CATZero X) (A : Prices.Atlas K X) {S : Finset X}
    {x : X}

def step (v : ℝ) := v+v^3
def high (T : ConeData X) (h : CATZero X) (x w : X) (t : ℝ) :=
  T.add h x (T.scale t w)
def slopeTwo (p : ℝ → ℝ) (t : ℝ) := (p (step t)-p t) / t^3

theorem bounds {p : ℝ → ℝ} (hp : ConvexOn ℝ (Set.Ici 0) p)
    {t : ℝ} (ht : 0 < t) (h1 : t < 1) :
    (p t-p 0)/t ≤ slopeTwo p t ∧ slopeTwo p t ≤ (p (2*t)-p t)/t := by
  have h0 : t < step t := lt_add_of_pos_right _ (by positivity)
  have hu : step t < 2*t := by
    have hq := pow_lt_one₀ ht.le h1 (show 2≠0 by decide)
    unfold step
    nlinarith only [mul_lt_mul_of_pos_left hq ht]
  have ha := Gain.slope_step hp le_rfl ht.le h0.le
  have hb := Gain.slope_step hp ht.le h0.le hu.le
  have ht3 : 0 < t^3 := by positivity
  rw [slopeTwo,div_le_div_iff₀ ht ht3,div_le_div_iff₀ ht3 ht]
  unfold step at ha hb ⊢
  constructor <;> linarith only [ha,hb]

theorem high_dist (hx : Horizontal T x) (w : X) {t : ℝ} (ht : 0 ≤ t) :
    dist x (high T h x w t) = t*dist T.vertex w := by
  have e := (hx.iso h).dist_eq T.vertex (T.scale t w)
  rw [T.add_vertex,length T ht] at e
  exact e

theorem secant_limit (hom : Homogeneous T A) (disc : Disciplined A)
    (hs : T.vertex ∈ S) (hx : Horizontal T x) (w : X) :
    Tendsto (fun t => slopeTwo (two T A S x (high T h x w t)) t)
      (𝓝[>] 0) (𝓝 (J A T S x)) := by
  have he := derivative A T hom disc hs x
  have hl : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hu := ((((he.comp (Filtration.positive_scale two_pos)).const_mul 2).sub he).add
    (hl.mul_const (2*dist T.vertex w)))
  rw [show 2*J A T S x-J A T S x+0*(2*dist T.vertex w)=J A T S x by ring] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' he hu ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht h1
    have ht : 0 < t := ht
    have q := (bounds (two_convex T A S x (high T h x w t)) ht h1).1
    rw [two_zero T A hs] at q
    exact le_trans (div_le_div_of_nonneg_right (le_sub_iff_add_le.mpr
      ((add_comm _ _).le.trans (two_bound T A disc S x _ ht.le).1)) ht.le) q
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht h1
  have ht : 0 < t := ht
  apply (bounds (two_convex T A S x (high T h x w t)) ht h1).2.trans
  have q := (two_bound T A disc S x (high T h x w t) (show 0 ≤ 2*t by positivity)).2
  have l := (two_bound T A disc S x (high T h x w t) ht.le).1
  rw [high_dist h hx w ht.le] at q
  simp only [Function.comp_apply]
  field_simp
  linarith only [q,l]

end BOne.Axis
