import BOne.CellBoundary

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

/-! Equal intersection radii imply the tiling identities by
algebra. Strict positivity of the weighted sum chooses the signs
of the chords, even for a negative threshold. -/
open Gauss Real Tilt
variable {δ ρ C ε : ℝ} {v : Profile}

structure Equal (v : Profile) : Prop where
  one : v.rad = v.cycle.rad
  two : v.cycle.rad = v.cycle.cycle.rad

theorem Equal.cycle (h : Equal v) : Equal v.cycle := ⟨h.two,(h.one.trans h.two).symm⟩

theorem Contact.same_radius (q : Contact v δ ρ C ε) (hr : 2*ε < v.r)
    (hs : 2*ε < v.s) (ht : 2*ε < v.t) : Equal v := by
  have h1 : v.rad ≤ v.cycle.rad := radius_order q.inside.d (q.order hs ht)
  have h2 : v.cycle.rad ≤ v.cycle.cycle.rad := radius_order q.inside.d (q.cycle.order ht hr)
  have h3 : v.cycle.cycle.rad ≤ v.rad := radius_order q.inside.d (q.cycle.cycle.order hr hs)
  exact ⟨h1.antisymm (h2.trans h3),h2.antisymm (h3.trans h1)⟩

theorem Family.equal (D : Family δ ρ C) : ∀ᶠ n in lane, Equal (D.p n) := by
  filter_upwards [D.loose,D.cycle.loose,D.cycle.cycle.loose] with n hr hs ht using
    (D.contact n).same_radius hr hs ht

def Profile.num (v : Profile) := v.x*sin v.a+v.y*sin v.b+v.z*sin v.c
def Profile.denom (v : Profile) := 2*sin v.a*sin v.b*sin v.c
def Profile.R (v : Profile) := v.num / v.denom

theorem Profile.cycle_num (v : Profile) : v.cycle.num=v.num := by
  simp only [num,cycle]
  ring

theorem Profile.cycle_R (v : Profile) : v.cycle.R=v.R := by
  rw [R,cycle_num,R]
  simp only [denom,cycle]
  ring

theorem Valid.num_pos (q : Valid v δ ρ) : 0 < v.num := by
  have he : v.num=v.height*v.sumSin := by
    rw [Profile.height,Profile.num,←q.rx,←q.sy,←q.tz]
    ring
  exact he.symm ▸ mul_pos (lt_of_lt_of_le (half_pos q.hρ) q.high) q.sine_positive

theorem Interior.sin_pos (q : Interior v δ ρ) : 0 < sin v.a :=
  sin_pos_of_pos_of_lt_pi q.pa q.lt_pi

theorem Interior.Rpos (q : Interior v δ ρ) : 0 < v.R :=
  div_pos q.num_pos (mul_pos (mul_pos (mul_pos (by norm_num) q.sin_pos)
    q.cycle.sin_pos) q.cycle.cycle.sin_pos)

theorem Valid.add_sin (q : Valid v δ ρ) :
    sin v.c = sin v.a*cos v.b + cos v.a*sin v.b := by
  rw [show v.c=π-(v.a+v.b) by linarith only [q.sum],sin_pi_sub,sin_add]

theorem Interior.rad_flip (q : Interior v δ ρ) :
    v.rad=Gauss.radius v.a v.z v.y := by
  apply mul_right_cancel₀ (pow_ne_zero 2 q.sin_pos.ne')
  rw [q.cross_eq,radial_formula ⟨q.pa,q.lt_pi⟩,Profile.cross]
  ring

theorem Interior.tile (q : Interior v δ ρ) (h : Equal v) :
    2*sin v.b*(v.y+cos v.a*v.z)=v.num := by
  let u := sin v.b*(v.y+cos v.a*v.z)
  let w := sin v.a*(v.x+cos v.b*v.z)
  have he : u+w=v.num := by
    unfold u w
    rw [Profile.num,q.add_sin]
    ring
  have hh := h.one
  rw [q.rad_flip] at hh
  change Gauss.radius v.a v.z v.y = Gauss.radius v.b v.z v.x at hh
  unfold Gauss.radius Gauss.cut at hh
  have eq := add_left_cancel hh
  have h1 := q.sin_pos
  have h2 : 0 < sin v.b := q.cycle.sin_pos
  field_simp at eq
  have hs : u^2=w^2 := by unfold u w;linarith only [eq]
  have hu := (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_right (by
    intro ha; linarith only [ha,he,q.num_pos])
  change 2*sin v.b*(v.y+cos v.a*v.z)=_
  rw [mul_assoc]
  change 2*u=_
  linarith only [he,hu]

end BOne.Cell
