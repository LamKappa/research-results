import BOne.MixPass
import BOne.Shrink

/-! All outputs of one integer Kronecker power, obtained by one
short-word program with two live buffers of exactly r^d entries. -/
set_option autoImplicit false
set_option maxHeartbeats 560000
namespace BOne.Mix
open Word3 Word3.Kron Word3.Ram BOne.Arrays
variable {X : Type} {C : Context X} {r : ℕ} {d : X → ℕ} (M : Mat r)
  {v : (x : X) → Vec r (d x)}

def twice (r : ℕ) (d : X → ℕ) (x : X) := r^d x + r^d x
def form {d : X → ℕ} (v : (x : X) → Vec r (d x)) (x : X) (j : Fin (axis r d x)) :=
  action M (v x) ((digits r _).symm j)

theorem run (hr : 0 < r) (w : Width C d) (h : Access C d v) :
    Can C (twice r d) (axis r d) (form M v) := by
  let q := axis r d
  have hq : NatFast C q := w.capacity r
  have hat : Can C q q (N:=q) (grid (Equiv.refl _) v) :=
    pointwise hq (h.view (Equiv.refl _) hr w)
  have start : Can C (Iter.area q q) q (Iter.first d (stack M v)) := by
    refine (hat.enlarge (U:=Iter.area q q) (R:=q) (fun _ => Nat.le_add_right ..)
      (fun _ => le_rfl)).replace ?_
    exact fun x j => (initial M (v x) ((digits r _).symm j)).symm
  have it := Iter.uniform (U:=q) (S:=q) (L:=q) w.read hq (fun _ => le_rfl)
    (safe M w (h.bound (Equiv.refl _) hr w)) start (pass M hr w)
  have cost : Can C (twice r d) q (Iter.last (stack M v)) := by
    refine it.tiny ((w.short.tiny.mul (Tiny.const _ 2)).add (Tiny.const _ 1)) ?_
    intro x
    rw [Nat.mul_add (q x + 1) _ 1,Nat.mul_one]
    have e : (q x + 1) * (d x * 2) = d x * (q x+q x+1) + d x := by ring
    rw [e]
    omega
  exact cost.replace fun x j => final M (v x) ((digits r _).symm j)

theorem read {Y : Type} {E : Context Y} {π : Y → X}
    (hr : 0 < r) (w : Width C d) (e : Embeds E C π)
    (t : Fill.Local E (axis r d ∘ π) (fun y => form M v (π y))) :
    Access E (d ∘ π) (fun y => action M (v (π y))) :=
  access (v:=fun y => action M (v (π y))) (Equiv.refl _) hr (w.pull e) t

end BOne.Mix
