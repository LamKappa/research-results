import BOne.AxisFree

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Spectral Word3 Filter Finset Radial

/-! The second secant insertion after translation and dilation. -/
variable {X K : Type} [MetricSpace X] [Field K] {T : ConeData X} (h : CATZero X)
    (A : Prices.Atlas K X) {S : Finset X} {x y : X}

def lowerList (T : ConeData X) (h : CATZero X) (S : Finset X) (x z : X) (t : ℝ) :=
  insert (T.scale t x) (insert (T.scale t (high T h x z t)) S)

def moved (T : ConeData X) (h : CATZero X) (S : Finset X) (y z : X) (t a b : ℝ) :=
  insert T.vertex (insert (T.scale a z)
    ((S.image (T.add h (T.scale t y))).image (T.scale b)))

def short (T : ConeData X) (h : CATZero X) (S : Finset X) (y z : X) (t : ℝ) :=
  moved T h S y z t t⁻¹ (t^3)⁻¹

theorem opposite_mul (e : ∀ z, T.pairing x z+T.pairing y z=0) {r : ℝ} (hr : 0 ≤ r) :
    ∀ w, T.pairing (T.scale r x) w + T.pairing (T.scale r y) w = 0 := by
  intro z
  rw [T.pairing_scale_left hr,T.pairing_scale_left hr,←mul_add,e,mul_zero]

theorem opposite_step (e : ∀ z, T.pairing x z+T.pairing y z=0) {t : ℝ} (ht : 0 < t) :
    T.add h (T.scale t y) (T.scale (step t) x) = T.scale (t^3) x := by
  have hy : Horizontal T y := ⟨x,fun z => by rw [add_comm,e]⟩
  apply Axis.ext T
  intro z
  rw [(hy.mul ht.le).dot h,T.pairing_scale_left ht.le,
    T.pairing_scale_left (by unfold step;positivity),T.pairing_scale_left (by positivity)]
  unfold step
  linarith only [congrArg (fun w => t*w) (e z)]

theorem inc_tr {T : ConeData X} {v : X} (hv : Horizontal T v) (S : Finset X) (z : X) :
    inc A (S.image (T.add h v)) (T.add h v z) = inc A S z := by
  rw [inc,←image_insert,tr A h hv,tr A h hv,inc]

theorem moved_eq (hom : Homogeneous T A) (e : ∀ z, T.pairing x z+T.pairing y z=0)
    (S : Finset X) (z : X) {t : ℝ} (ht : 0 < t) :
    inc A (lowerList T h S x z t) (T.scale (step t) x)/t^3 =
      inc A (short T h S y z t) x := by
  have ht3 : 0 < t^3 := by positivity
  have hx : Horizontal T x := ⟨y,e⟩
  have hy : Horizontal T y := ⟨x,fun z => by rw [add_comm,e]⟩
  have he := opposite_mul e ht.le
  have he1 : T.add h (T.scale t y) (T.scale t x) = T.vertex :=
    T.add_opposite h (opposites he).symm
  have he2 : T.add h (T.scale t y) (T.scale t (high T h x z t)) = T.scale (t*t) z := by
    rw [high,hx.scale_add h _ ht.le,Horizontal.inverse h he,T.scale_mul ht.le ht.le]
  rw [←inc_tr h A (hy.mul ht.le),lowerList,image_insert,image_insert,he1,he2,
    opposite_step h e ht,ratio A T hom _ x ht3,image_insert,image_insert,
    T.scale_vertex (by positivity),T.scale_mul (by positivity) (by positivity),
    show (t^3)⁻¹*(t*t)=t⁻¹ by field_simp,short,moved]

theorem short_lower (disc : Disciplined A) (hom : Homogeneous T A) (hs : T.vertex ∈ S)
    (hy : y ∈ S) (x z : X) {t : ℝ} (ht : 0 < t) :
    J A T (insert z S) x ≤ inc A (short T h S y z t) x := by
  apply le_trans _ (jle A T _ _)
  refine j_generated h A disc hom (mem_insert_of_mem hs) (mem_insert_self ..) ?_ _
  intro u hu
  rcases mem_insert.mp hu with rfl|hu
  · exact .base (mem_insert_of_mem hs)
  rcases mem_insert.mp hu with rfl|hu
  · exact .scale (by positivity) (.base (mem_insert_self ..))
  obtain ⟨_,hh,rfl⟩ := mem_image.mp hu
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hh
  exact .scale (by positivity) (.add (.scale ht.le (.base (mem_insert_of_mem hy)))
    (.base (mem_insert_of_mem ha)))

end BOne.Axis
