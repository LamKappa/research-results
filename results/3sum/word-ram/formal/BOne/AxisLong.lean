import BOne.AxisShort

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 820000
open scoped Classical Topology
namespace BOne.Axis
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Spectral Word3 Filter Finset Radial

open TangentCone
variable {X K : Type} [MetricSpace X] [Field K] {T : ConeData X} (h : CATZero X)
    (A : Prices.Atlas K X) {S : Finset X} {x y : X}

def translated (T : ConeData X) (h : CATZero X) (y : X) (s L : ℝ) (S : Finset X) :=
  (S.image (T.scale L)).image (T.add h (T.scale s y))

theorem lower_s (hom : Homogeneous T A) (S : Finset X) (x : X) {s L : ℝ}
    (hs : 0 < s) (hL : 0 < L) :
    s*J A T S x ≤ inc A (S.image (T.scale L)) (T.scale s x) := by
  have hi := mul_le_mul_of_nonneg_left (below A T S x (div_pos hL hs)) hs.le
  rw [←inc_scale A T hom _ _ hs,image_image] at hi
  have eq : T.scale s ∘ T.scale (L/s) = T.scale L := by
    funext p
    rw [Function.comp_apply,T.scale_mul hs.le (by positivity),mul_div_cancel₀ _ hs.ne']
  rwa [eq] at hi

theorem lower_diff (disc : Disciplined A) (hom : Homogeneous T A)
    (p : X) (e : ∀ z, T.pairing x z+T.pairing y z=0)
    (h0S : T.vertex ∈ S) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) :
    s*J A T S x - 2*dist T.vertex p ≤
      Diagonal.cost A (insert p (translated T h y s L S)) -
      Diagonal.cost A (insert (slide T h p y s) (translated T h y s L S)) := by
  let U := S.image (T.scale L)
  have hx : Horizontal T x := ⟨_,e⟩
  have hy : Horizontal T y := ⟨x,fun z => by rw [add_comm,e]⟩
  have l := lower_s A hom S x hs hL
  have hm := transport A disc U (T.scale s x) (slide T h p x s)
  have h0 : dist (T.scale s x) (slide T h p x s) = dist T.vertex p := by
    simpa only [slide,T.add_vertex] using ((hx.mul hs.le).iso h).dist_eq T.vertex p
  rw [h0] at hm
  have h1 : Diagonal.cost A (insert p (translated T h y s L S)) =
        Diagonal.cost A (insert (slide T h p x s) U) := by
    have he : ∀ w, T.pairing (T.scale s y) w + T.pairing (T.scale s x) w = 0 := by
      intro w
      rw [T.pairing_scale_left hs.le,T.pairing_scale_left hs.le,add_comm,←mul_add,e,mul_zero]
    rw [←tr A h (hx.mul hs.le),image_insert,translated,image_image,image_image]
    have q : (T.add h (T.scale s x) ∘ T.add h (T.scale s y)) ∘ T.scale L = T.scale L :=
      funext (fun i => Horizontal.inverse h he _)
    rw [q]
    rfl
  have h2 : Diagonal.cost A (insert (slide T h p y s) (translated T h y s L S)) =
      Diagonal.cost A (insert p U) := by
    rw [←tr A h (hy.mul hs.le) (insert p U),image_insert]
    rfl
  rw [h1,h2]
  have b := inc_near A disc p (mem_image_of_mem (T.scale L) h0S)
  rw [T.scale_vertex hL.le,dist_comm] at b
  unfold inc at l b
  dsimp only [U] at *
  linarith only [l,b,hm]

end BOne.Axis
