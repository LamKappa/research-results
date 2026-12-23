import Candidate.CashLower
namespace OnlineRTSP.Listing
open Deterministic
variable {x y w z r a b k p q e d c : Rat} {f g : Rat → Rat}


structure Mixture (x y z w r : Rat) : Prop where
  nx : 0 < x
  ny : 0 < y
  nz : 0 < z
  low : 0 ≤ w
  high : w ≤ 1
  residual : 0 ≤ r
  left : r ≤ x
  right : r ≤ y
  middle : r ≤ z
  atValue : z=(1-w)*x+w*y

def Convex (x y z w : Rat) (f : Rat → Rat) := f z ≤ (1-w)*f x+w*f y

theorem Convex.plus (h : Convex x y z w f) (p : Convex x y z w g) :
    Convex x y z w (fun s => f s+g s) := by unfold Convex at *;grind

theorem Convex.times (h : Convex x y z w f) (p : 0 ≤ k) :
    Convex x y z w (fun s => k*f s) := by
  unfold Convex at *;have := Rat.mul_le_mul_of_nonneg_left h p;grind

theorem Convex.congr (h : Convex x y z w f) (l : f x=g x) (u : f y=g y) (m : f z=g z) :
    Convex x y z w g := by unfold Convex;rw [←l,←u,←m];exact h

theorem Mixture.affine (m : Mixture x y z w r) (a b : Rat) :
    Convex x y z w (fun s => a*s+b) := by unfold Convex;rw [m.atValue];grind

theorem Mixture.tangent (m : Mixture x y z w r)
    (bound : ∀ t, 0<t → r≤t → f z+k*(t-z) ≤ f t) : Convex x y z w f := by
  have a := Rat.mul_le_mul_of_nonneg_left (bound _ m.nx m.left)
    (show 0 ≤ 1-w by have := m.high;grind)
  have b := Rat.mul_le_mul_of_nonneg_left (bound _ m.ny m.right) m.low
  have p := congrArg (fun v => k*v) m.atValue
  unfold Convex;grind

theorem pos_inverse (a : 0<x) : 0<x⁻¹ ∧ x*x⁻¹=1 ∧ x⁻¹*x=1 := by
  have t := Rat.mul_inv_cancel x (Rat.ne_of_gt a)
  exact ⟨Rat.inv_pos.mpr a,t,by rw [Rat.mul_comm,t]⟩

theorem inv_bound (a : 0<x) (b : 0<y) :
    y⁻¹-y⁻¹*y⁻¹*(x-y) ≤ x⁻¹ := by
  obtain ⟨u,e,_⟩ := pos_inverse a
  obtain ⟨_,h,_⟩ := pos_inverse b
  have k := congrArg (fun z => y⁻¹*y⁻¹*z) e
  have t := congrArg (fun z => y⁻¹*x⁻¹*z) h
  have d := sq_nn (x⁻¹-y⁻¹)
  unfold sq at d
  apply Rat.le_of_mul_le_mul_right _ u;grind

theorem Mixture.inverse (m : Mixture x y z w r) :
    Convex x y z w (fun s => s⁻¹) := by
  refine m.tangent (k:= -(z⁻¹*z⁻¹)) ?_
  intro t pos _
  have := inv_bound pos m.nz;grind

theorem inv_square (u : 0<x) (v : 0<y) :
    y⁻¹*y⁻¹-2*y⁻¹*y⁻¹*y⁻¹*(x-y) ≤ x⁻¹*x⁻¹ := by
  obtain ⟨a,e,_⟩ := pos_inverse u
  obtain ⟨b,h,_⟩ := pos_inverse v
  have t := Rat.mul_nonneg (sq_nn (x⁻¹-y⁻¹)) (show 0 ≤ x⁻¹+2*y⁻¹ by grind)
  have e1 := congrArg (fun z => (2*y⁻¹*y⁻¹*y⁻¹)*z) e
  have h1 := congrArg (fun z => (2*y⁻¹*y⁻¹*x⁻¹)*z) h
  unfold sq at t
  apply Rat.le_of_mul_le_mul_right _ a;grind

theorem Mixture.squareInv (m : Mixture x y z w r) :
    Convex x y z w (fun s => s⁻¹*s⁻¹) := by
  refine m.tangent (k:= -(2*z⁻¹*z⁻¹*z⁻¹)) ?_
  intro t pos _
  have := inv_square pos m.nz;grind

end OnlineRTSP.Listing
