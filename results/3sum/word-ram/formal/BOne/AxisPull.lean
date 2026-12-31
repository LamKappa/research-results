import BOne.AxisSplit
import BOne.AxisPair

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Spectral Word3 Filter Finset Radial

/-! The backward secant is bounded by every tangent insertion.
Translate the old base first. No identification of different tangent
spaces or of their separately chosen atlases is necessary. -/
open TangentCone
variable {X K : Type} [MetricSpace X] [Field K] {T : ConeData X} (h : CATZero X)
    {A : Prices.Atlas K X} {p : X} {S : Finset X} {x y : X}

theorem across {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (e : ∀ z, T.pairing x z + T.pairing y z = 0) :
    dist (T.scale r x) (T.scale s y) = (r+s)*dist T.vertex x := by
  obtain ⟨he,hp⟩ := opposites e
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [T.dist_sq,T.normSq_scale hr,T.normSq_scale hs,T.pairing_scale hr hs,←he,hp,mul_pow]
  change _ = (r+s)^2 * T.normSq x
  ring

def slide (T : ConeData X) (h : CATZero X) (p x : X) (r : ℝ) := T.add h (T.scale r x) p

theorem Horizontal.slide_d (hx : Horizontal T x) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (slide T h p x r) (slide T h p x s) = |r-s| * dist T.vertex x :=
  ((hx.mul hr).moves h (hx.mul hs) p).trans (apart T hr hs x)

theorem Horizontal.zero_slide (T : ConeData X) (p x : X) : slide T h p x 0 = p := by
  rw [slide,T.scale_zero,T.add_comm,T.add_vertex]

theorem Horizontal.along (hx : Horizontal T x) (p : X) {c r : ℝ} (hc : 0 < c)
    (hr : r ∈ Set.Icc (0:ℝ) 1) :
    h.segment p (slide T h p x c) r = slide T h p x (r*c) := by
  have hr' := mul_nonneg hr.1 hc.le
  have hz (u : ℝ) (hu : 0 ≤ u) : dist p (slide T h p x u) = u*dist T.vertex x :=
    ((hx.mul hu).join h p).trans (length _ hu _)
  symm
  apply h.eq_segment_of_dist hr
  · rw [hz c hc.le,hz _ hr',mul_assoc]
  rw [hz c hc.le,hx.slide_d h hr' hc.le,abs_of_nonpos
    (sub_nonpos.mpr (mul_le_of_le_one_left hc.le hr.2))]
  ring

include h in
theorem secant (A : Prices.Atlas K X) (S : Finset X) (p : X)
    (e : ∀ z, T.pairing x z + T.pairing y z = 0) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    r * (Diagonal.cost A (insert p S) - Diagonal.cost A (insert (slide T h p y s) S)) ≤
      s * inc A (insert p S) (slide T h p x r) := by
  have hx : Horizontal T x := ⟨y,e⟩
  have hy : Horizontal T y := ⟨x,fun z => (add_comm _ _).trans (e z)⟩
  have hp : dist (slide T h p y s) p = s*dist T.vertex x := by
    rw [dist_comm,slide,(hy.mul hs.le).join h,length T hs.le,radius_eq e]
  have hq : dist p (slide T h p x r) = r*dist T.vertex x := by
    rw [slide,(hx.mul hr.le).join h,length T hr.le]
  have ha : dist (slide T h p y s) (slide T h p x r) = (r+s)*dist T.vertex x := by
    rw [dist_comm,slide,slide,(hx.mul hr.le).moves h (hy.mul hs.le),across hr.le hs.le e]
  have hb := Radial.interpolate A S (slide T h p y s) (slide T h p x r) p
    (by positivity : 0 ≤ s/(r+s)) ((div_le_one (by positivity)).mpr (by linarith))
    (by rw [hp,ha];field_simp) (by rw [hq,ha];field_simp;ring)
  have hc := Diagonal.mono_cost A (insert_subset_insert (slide T h p x r) (subset_insert p S))
  field_simp at hb
  unfold inc
  linarith only [hb,mul_le_mul_of_nonneg_left hc hs.le]

end BOne.Axis
