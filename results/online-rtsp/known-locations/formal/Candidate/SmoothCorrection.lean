import Candidate.Perspective
namespace OnlineRTSP.Listing
open Deterministic
variable {x y w z r a b k p q e d c : Rat} {f g : Rat → Rat}


def quadraticPart (r s : Rat) := 2*s⁻¹*s⁻¹-r*s⁻¹*s⁻¹*s⁻¹

theorem residual_sign {u v : Rat} (a : 0 < u) (b : 0 < v) (c : r*u ≤ 1) (e : r*v ≤ 1) :
    0 ≤ 2*u+4*v-r*(u*u+2*u*v+3*v*v) := by
  have p := Rat.mul_le_mul_of_nonneg_right c (Rat.le_of_lt a)
  have q := Rat.mul_le_mul_of_nonneg_right c (Rat.le_of_lt b)
  have w := Rat.mul_le_mul_of_nonneg_right e (Rat.le_of_lt a)
  have z := Rat.mul_le_mul_of_nonneg_right e (Rat.le_of_lt b)
  grind

theorem residual_bound (s : 0 < x) (t : 0 < y) (l : r ≤ x) (j : r ≤ y) :
    quadraticPart r y+(-4*y⁻¹*y⁻¹*y⁻¹+3*r*y⁻¹*y⁻¹*y⁻¹*y⁻¹)*(x-y) ≤
    quadraticPart r x := by
  obtain ⟨a,u,_⟩ := pos_inverse s
  obtain ⟨b,v,_⟩ := pos_inverse t
  have h := Rat.mul_le_mul_of_nonneg_right l (Rat.le_of_lt a)
  have k := Rat.mul_le_mul_of_nonneg_right j (Rat.le_of_lt b)
  rw [u] at h;rw [v] at k
  have z := Rat.mul_nonneg (sq_nn (x⁻¹-y⁻¹)) (residual_sign a b h k)
  have eq := congrArg (fun p => (-4*y⁻¹*y⁻¹*y⁻¹+3*r*y⁻¹*y⁻¹*y⁻¹*y⁻¹)*p) u
  have d := congrArg (fun p => (-4*y⁻¹*y⁻¹+3*r*y⁻¹*y⁻¹*y⁻¹)*x⁻¹*p) v
  apply Rat.le_of_mul_le_mul_right _ a
  unfold quadraticPart;unfold sq at z;grind

theorem Mixture.adjustment (m : Mixture x y z w r) : Convex x y z w (quadraticPart r) :=
  m.tangent (fun _ p h => residual_bound p m.nz h m.middle)

def clip (k p s : Rat) := s*sq (positive (p/s-k))

theorem hinge_floor (a0 : 0 ≤ a) (p k : Rat) (s : 0 < x) :
    2*a*p-(2*a*k+sq a)*x ≤ clip k p x := by
  let v := p/x-k
  have q : 2*a*v-sq a ≤ sq (positive v) := by
    have h : v ≤ positive v := by unfold positive;grind
    have := Rat.mul_le_mul_of_nonneg_left h a0
    have := sq_nn (positive v-a)
    unfold sq at *;grind
  have t := Rat.mul_le_mul_of_nonneg_right q (Rat.le_of_lt s)
  have e := Rat.div_mul_cancel (a:=p) (Rat.ne_of_gt s)
  have u := congrArg (fun i => 2*a*i) e
  unfold clip;unfold v at t;grind

theorem hinge_tight (p k : Rat) (s : 0 < x) :
    let a := positive (p/x-k)
    clip k p x=2*a*p-(2*a*k+sq a)*x := by
  let u := p/x
  have e : u*x=p := Rat.div_mul_cancel (Rat.ne_of_gt s)
  change x*sq (positive (u-k))=2*positive (u-k)*p-(2*positive (u-k)*k+sq (positive (u-k)))*x
  rw [←e]
  unfold positive sq;rw [Rat.max_def];split <;> grind

theorem Mixture.clip (m : Mixture x y z w r) (k p : Rat) :
    Convex x y z w (Listing.clip k p) := by
  let a := positive (p/z-k)
  have n : 0 ≤ a := by unfold a positive;grind
  have h : Listing.clip k p z=2*a*p-(2*a*k+sq a)*z := hinge_tight p k m.nz
  apply m.tangent (k:= -(2*a*k+sq a))
  intro t v _
  have := hinge_floor n p k v;grind

theorem Mixture.hinges (m : Mixture x y z w r) (p : Rat) {l : List (Rat × Rat)}
    (nonneg : ∀ j ∈ l, 0 ≤ j.2) :
    Convex x y z w (fun s => s*fees l (p/s)) := by
  induction l with
  | nil =>
    change Convex x y z w (fun x => x*0)
    unfold Convex;grind
  | cons a l ih =>
    have h := (m.clip a.1 p).times (nonneg a (.head _))
    have t := ih (fun i u => nonneg i (.tail _ u))
    have c := h.plus t
    have eq (s : Rat) : a.2*Listing.clip a.1 p s+s*fees l (p/s)=s*fees (a::l) (p/s) := by
      change _=s*(a.2*sq (positive (p/s-a.1))+fees l (p/s));unfold Listing.clip;grind
    exact c.congr (eq _) (eq _) (eq _)
end OnlineRTSP.Listing
