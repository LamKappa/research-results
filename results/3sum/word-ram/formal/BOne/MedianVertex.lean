import BOne.MedianExist

/-! A zero arm. Add the nonsmooth term to the quadratic majorant,
apply midpoint variance, and test at a point of the opposite edge.
This uses no division by a missing radius. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
namespace BOne.Median
open OAI.HyperbolicObstruction
variable {X : Type} [MetricSpace X]

theorem mid_convex (h : CATZero X) (o x y : X) :
    dist (h.mid x y) o ≤ (dist x o + dist y o) / 2 := by
  have h1 := h.mid_cn x y o
  rw [dist_comm o,dist_comm o x,dist_comm o y] at h1
  have h2 := sq_le_sq.mpr ((abs_dist_sub_le x y o).trans (le_abs_self _))
  apply (sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ (dist x o + dist y o) / 2)).mp
  linarith only [h1, h2]

def mixed (a l k : ℝ) (x y z w : X) :=
  2*a*dist w x + l*dist w y ^ 2 + k*dist w z ^ 2

theorem mixed_variance (h : CATZero X) {a l k : ℝ} (ha : 0 ≤ a) (hl : 0 < l)
    (hk : 0 < k) (x y z : X)
    (hm : ∀ w, mixed a l k x y z x ≤ mixed a l k x y z w) (w : X) :
    mixed a l k x y z x + (l+k)*dist x w^2 ≤ mixed a l k x y z w := by
  let f := fun u => mixed a l k x y z u / (l+k)
  have hp : 0 < l+k := by positivity
  have hc (u v : X) : f (h.mid u v) ≤ (f u + f v) / 2 - dist u v ^ 2 / 4 := by
    have hy := h.mid_cn u v y
    have hz := h.mid_cn u v z
    rw [dist_comm y,dist_comm y u,dist_comm y v] at hy
    rw [dist_comm z,dist_comm z u,dist_comm z v] at hz
    dsimp [f,mixed]
    field_simp
    linear_combination (16*a) * mid_convex h x u v + (8*l)*hy + (8*k)*hz
  have hu := strongly_convex_variance h.mid h.dist_left_mid f hc x
    (fun u => div_le_div_of_nonneg_right (hm u) hp.le) w
  dsimp [f] at hu
  field_simp at hu
  linarith only [hu]

theorem vertex_algebra {l k s t a d w : ℝ} (hl : 0 < l) (hk : 0 < k)
    (hm : l*s^2 + k*t^2 + (l+k)*w^2 ≤
      2*a*w + l*(k/(l+k)*d)^2 + k*((1-k/(l+k))*d)^2) :
    (l*s)^2+(k*t)^2+l*k*(s^2+t^2-d^2) ≤ a^2 := by
  have hp : 0 < l+k := by positivity
  have he : l*(k/(l+k)*d)^2 + k*((1-k/(l+k))*d)^2 = l*k*d^2/(l+k) := by
    field_simp
    ring
  rw [add_assoc (2*a*w),he,add_comm (2*a*w),←sub_le_iff_le_add,le_div_iff₀ hp] at hm
  linarith only [hm,sq_nonneg ((l+k)*w-a)]

theorem vertex (h : CATZero X) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c)
    (x y z : X) (hs : 0 < dist x y) (ht : 0 < dist x z)
    (hm : ∀ w, b*dist x y + c*dist x z ≤ a*dist w x + b*dist w y + c*dist w z) :
    b^2+c^2+b*c*(dist x y^2+dist x z^2-dist y z^2)/(dist x y*dist x z) ≤ a^2 := by
  let l := b / dist x y
  let k := c / dist x z
  have hl : 0 < l := by unfold l;positivity
  have hk : 0 < k := by unfold k;positivity
  have he : l*dist x y = b := div_mul_cancel₀ _ hs.ne'
  have hu : k*dist x z = c := div_mul_cancel₀ _ ht.ne'
  have min' (w : X) : mixed a l k x y z x ≤ mixed a l k x y z w := by
    have hm' := hm w
    rw [←he,←hu] at hm'
    unfold mixed
    rw [dist_self]
    linear_combination 2*hm' + l*sq_nonneg (dist x y-dist w y) +
      k*sq_nonneg (dist x z-dist w z)
  have hq : k/(l+k) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
  have hh := mixed_variance h ha hl hk x y z min' (h.segment y z (k/(l+k)))
  unfold mixed at hh
  rw [dist_self,mul_zero,zero_add,dist_comm (h.segment y z _) y,h.segment_left y z hq,h.segment_right y z hq,
    dist_comm (h.segment y z _) x] at hh
  have v := vertex_algebra hl hk hh
  rw [he,hu] at v
  rwa [show b*c*(dist x y^2+dist x z^2-dist y z^2)/(dist x y*dist x z) =
     l*k*(dist x y^2+dist x z^2-dist y z^2) by unfold l k;ring]

end BOne.Median
