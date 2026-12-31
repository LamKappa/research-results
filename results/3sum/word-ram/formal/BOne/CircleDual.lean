import BOne.CircleBend

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 770000
open scoped Classical Topology
namespace BOne.Circle
open Filter Set Real

/-! Exact supporting rational inequality. Testing 1/H by the
square-completion formula at the perturbed first denominator avoids
differentiating a reciprocal twice. -/
variable {H P u v U V x y h w : ℝ}

theorem inverse_gain (h0 : 0 < H) (hp : 0 < P) (u U : ℝ) :
    2*u*H*U - u^2*H - P*U^2 ≤ u^2*H^2*(P⁻¹-H⁻¹) := by
  have he : u^2*H^2*(P⁻¹-H⁻¹) - (2*u*H*U-u^2*H-P*U^2) = (u*H-P*U)^2/P := by
    field_simp
    ring
  rw [←sub_nonneg,he]
  positivity

theorem ratio_step (hv : 0 < v) (hV : 0 < V) (u U : ℝ) :
    2*(u/v)*U - (u/v)*u - (u/v)^2*(V-v) ≤ U^2/V := by
  field_simp
  linarith only [sq_nonneg (U*v-V*u)]

theorem x_step (hx : 0 < x) (hh : 0 < x+h) (hU : U-u=h*w) :
    2*u*x⁻¹*U - u^2*x⁻¹ - U^2*(x+h)⁻¹ =
      (u/x)^2*h-h^2*((w-u/x)^2/(x+h)) := by
  rw [show U=u+h*w by linarith only [hU]]
  field_simp
  ring

theorem y_step (hU : U-u=h*w) (y : ℝ) :
    2*u*y⁻¹*U - u^2*y⁻¹ - U^2*y⁻¹ = -h^2*(w^2/y) := by
  rw [show U=u+h*w by linarith only [hU]]
  ring

theorem dual {a b ρ : ℝ} (hu : 0 < u) (hv : 0 < v) (hU : 0 < U)
    (hV : 0 < V) (hx : 0 < x) (hh : 0 < x+h) (he : U-u=h*w)
    (hb : 0 ≤ b)
    (h0 : H = 2*a/u - b/v + ρ*(x⁻¹+y⁻¹))
    (h1 : P = 2*a/U - b/V + ρ*((x+h)⁻¹+y⁻¹))
    (hH : 0 < H) (hP : 0 < P) :
    2*a*(U-u) - b*(u/v)^2*(V-v) + ρ*((u/x)^2*h-h^2*((w-u/x)^2/(x+h)+w^2/y)) ≤
      u^2*H^2*(P⁻¹-H⁻¹) := by
  have he1 : u*H = 2*a - b*(u/v) + ρ*u*(x⁻¹+y⁻¹) := by
    rw [h0,mul_add,mul_sub,mul_div_cancel₀ _ hu.ne']
    ring
  have he2 : P*U^2 = 2*a*U - b*(U^2/V) + ρ*U^2*((x+h)⁻¹+y⁻¹) := by
    rw [h1,add_mul,sub_mul,show 2*a/U*U^2=2*a*U by field_simp]
    ring
  apply le_trans _ (inverse_gain hH hP u U)
  rw [he2, show 2*u*H*U-u^2*H=(u*H)*(2*U-u) by ring,he1]
  linear_combination b*(ratio_step hv hV u U)-ρ*(x_step hx hh he)-ρ*(y_step he y)

end BOne.Circle
