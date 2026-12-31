import BOne.AxisAffine

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Spectral Word3 Filter Finset Radial

/-! Angle-cell gain interpolation under simultaneous affine changes
of the spectators' denominators. The fixed list supplies the origin
and both negative directions. -/
open Filtration
variable {X K I : Type} [MetricSpace X] [Field K] [Fintype I] [DecidableEq I]
  {T : ConeData X} (h : CATZero X) (A : Prices.Atlas K X)
  {S : Finset X} {x y w n : X}

def pull (T : ConeData X) (h : CATZero X) (S : Finset X) (n : X)
    (z : I → X) (a : I → ℝ) :=
  S ∪ univ.image (T.add h n ∘ feeSites T z a)

omit [DecidableEq I] in
theorem shifted (e : ∀ z, T.pairing w z+T.pairing n z=0) (S : Finset X)
    (z : I → X) (a : I → ℝ) (x u : X) (t : ℝ) :
    (interim T h (pull T h S n z a) x u t).image (T.add h w) =
      joined T ((interim T h S x u t).image (T.add h w)) z a := by
  have q : T.add h w ∘ (T.add h n ∘ feeSites T z a) = feeSites T z a :=
    funext (fun i => Horizontal.inverse h (x:=n) (y:=w)
      (fun z => (add_comm _ _).trans (e z)) _)
  simp only [interim,pull,joined,image_insert,image_union,image_image,q,insert_union]

theorem ordinary_mix (g : Gains T A) (e : ∀ z, T.pairing w z+T.pairing n z=0)
    (hn : n ∈ S) (z : I → X) (x u : X) {a b : I → ℝ}
    (ha : Press.Pos a) (hb : Press.Pos b) {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1)
    {t : ℝ} (ht : 0 < t) :
    min (small_gain T h A (pull T h S n z a) x u t)
      (small_gain T h A (pull T h S n z b) x u t) ≤
        small_gain T h A (pull T h S n z (blend a b v)) x u t := by
  have hw : Horizontal T w := ⟨_,e⟩
  let V := (interim T h S x u t).image (T.add h w)
  let q := T.add h w (T.scale (step t) (high T h x u t))
  have hz : T.vertex ∈ V := mem_image.mpr
    ⟨n,mem_insert_of_mem (mem_insert_of_mem hn),T.add_opposite h (opposites e)⟩
  have he (r : I → ℝ) : small_gain T h A (pull T h S n z r) x u t =
      inc A (joined T V z r) q / t^3 := by
    rw [small_gain,←inc_tr h A hw,shifted h e]
  rw [he,he,he,min_div_div_right (by positivity : 0 ≤ t^3)]
  exact div_le_div_of_nonneg_right (affine T A g V hz z q ha hb hv) (by positivity)

theorem shifted_gain (hom : Homogeneous T A) (disc : Disciplined A) (g : Gains T A)
    (e : ∀ z, T.pairing w z+T.pairing n z=0)
    (ee : ∀ z, T.pairing x z+T.pairing y z=0)
    (hn : n ∈ S) (hy : y ∈ S) (hs : T.vertex ∈ S) (z : I → X) (u : X)
    {a b : I → ℝ} (ha : Press.Pos a) (hb : Press.Pos b)
    {v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) 1) :
    min (charge_gain T A (pull T h S n z a) x u) (charge_gain T A (pull T h S n z b) x u) ≤
      charge_gain T A (pull T h S n z (blend a b v)) x u := by
  have lim (r : I → ℝ) := gain_limit h A hom disc ee
    (S:=pull T h S n z r) (mem_union_left _ hs) (mem_union_left _ hy) u
  apply le_of_tendsto_of_tendsto ((lim a).min (lim b)) (lim _)
  filter_upwards [self_mem_nhdsWithin] with t ht using ordinary_mix h A g e hn z x u ha hb hv ht

end BOne.Axis
