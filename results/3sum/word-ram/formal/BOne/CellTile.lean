import BOne.CellCircle

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
open scoped Classical Topology RealInnerProductSpace
namespace BOne.Cell
open OAI.HyperbolicObstruction OAI.LinearAlgebra.MatrixExponent Word3 Radial Axis Filter Finset

open Gauss Real Tilt
variable {δ ρ C ε : ℝ} {v : Profile}

/-! A circumcenter obtained entirely from the scalar equations. -/
theorem Interior.other_tile (q : Interior v δ ρ) (h : Equal v) :
    2*sin v.c*(v.z+cos v.a*v.y)=v.num := by
  have h2 : 2*sin v.a*(v.x+cos v.c*v.y)=v.num := by
    rw [←v.cycle_num,←v.cycle.cycle_num]
    exact q.cycle.cycle.tile h.cycle.cycle
  have hx : sin v.b = sin v.c*cos v.a + cos v.c*sin v.a := q.cycle.cycle.add_sin
  rw [Profile.num] at h2 ⊢
  linarith only [h2,congrArg (· * v.y) hx]

theorem Interior.y_tile (q : Interior v δ ρ) (h : Equal v) : v.y=v.R*cos v.b := by
  have h1 := q.tile h
  have h2 := q.other_tile h
  have hs := q.sin_pos
  have ht : 0 < sin v.b := q.cycle.sin_pos
  have hu : 0 < sin v.c := q.cycle.cycle.sin_pos
  have he : 2*sin v.b*sin v.c*v.y*sin v.a^2 =
      v.num*(sin v.c-cos v.a*sin v.b) := by
    rw [sin_sq]
    linear_combination sin v.c*h1 - (sin v.b*cos v.a)*h2
  have hh : sin v.c-cos v.a*sin v.b=sin v.a*cos v.b := by
    linarith only [q.add_sin]
  rw [hh] at he
  unfold Profile.R Profile.denom
  field_simp
  apply mul_right_cancel₀ hs.ne'
  linarith only [he]

theorem Interior.x_tile (q : Interior v δ ρ) (h : Equal v) : v.x=v.R*cos v.a := by
  rw [←v.cycle_R,←v.cycle.cycle_R]
  exact q.cycle.cycle.y_tile h.cycle.cycle

structure Tiled (v : Profile) : Prop where
  positive : 0 < v.R
  tx : v.x=v.R*cos v.a
  ty : v.y=v.R*cos v.b
  tz : v.z=v.R*cos v.c

theorem Interior.tiled (q : Interior v δ ρ) (h : Equal v) : Tiled v :=
  ⟨q.Rpos,q.x_tile h,q.y_tile h,by rw [←v.cycle_R];exact q.cycle.y_tile h.cycle⟩

theorem Tiled.cycle (h : Tiled v) : Tiled v.cycle := by
  constructor <;> rw [v.cycle_R]
  · exact h.positive
  · exact h.ty
  · exact h.tz
  exact h.tx

theorem Follows.R {p : ℕ → Profile} (h : Follows p v) (q : Interior v δ ρ) :
    Approaches (fun n => (p n).R) v.R := by
  have hn := ((h.x.mul (approach_sin h.a)).add
    (h.y.mul (approach_sin h.b))).add (h.z.mul (approach_sin h.c))
  have hd := (((approach_sin h.a).const_mul 2).mul (approach_sin h.b)).mul (approach_sin h.c)
  exact hn.div hd (mul_pos (mul_pos (mul_pos (by norm_num) q.sin_pos)
    q.cycle.sin_pos) q.cycle.cycle.sin_pos).ne'

theorem Family.tiled (D : Family δ ρ C) : ∀ᶠ n in lane, Tiled (D.p n) :=
  D.equal.mono fun n hn => (D.contact n).tiled hn

theorem Family.closed (D : Family δ ρ C) : Tiled D.v := by
  have h := D.limit.R D.interior
  exact ⟨D.interior.Rpos,
    tendsto_nhds_unique_of_eventuallyEq D.limit.x
      (h.mul ((continuous_cos.tendsto _).comp D.limit.a)) (D.tiled.mono fun _ hv => hv.tx),
    tendsto_nhds_unique_of_eventuallyEq D.limit.y
      (h.mul ((continuous_cos.tendsto _).comp D.limit.b)) (D.tiled.mono fun _ hv => hv.ty),
    tendsto_nhds_unique_of_eventuallyEq D.limit.z
      (h.mul ((continuous_cos.tendsto _).comp D.limit.c)) (D.tiled.mono fun _ hv => hv.tz)⟩

end BOne.Cell
