import BOne.GridRun
import BOne.MixRun

/-! Realized bilinear transform with unboundedly many dimensions,
fixed matrices, short signed entries and explicit accessors. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace BOne.Mix
open Word3 Word3.Kron Word3.Ram BOne.Arrays
variable {X : Type} {C : Context X} {r : ℕ} {d : X → ℕ} (A B O : Mat r)
  {v u : (x : X) → Vec r (d x)}

theorem apply_grid (hr : 0 < r) (w : Width C d) (h : Access C d v) :
    Made C (Equiv.refl (Fin r)) d (twice r d) (axis r d) (fun x => action A (v x)) :=
  ⟨fun _ => Nat.le_add_right ..,output A w (h.bound (Equiv.refl _) hr w),run A hr w h⟩

theorem space_fast (r : ℕ) (w : Width C d) : NatFast C (twice r d) :=
  (w.capacity r).add (w.capacity r)

def six (r : ℕ) (d : X → ℕ) (x : X) := (twice r d x+twice r d x)+twice r d x

theorem contraction (hr : 0 < r) (w : Width C d) (h : Access C d v) (k : Access C d u) :
    Made C (Equiv.refl (Fin r)) d (six r d) (axis r d)
      (fun x => contract A B O (v x) (u x)) := by
  let q := axis r d
  let W := twice r d
  let g := fun x => action O (fun j => action A (v x) j * action B (u x) j)
  have eq : (fun x => contract A B O (v x) (u x)) = g :=
    funext fun x => (tensor_eq_contract A B O (v x) (u x)).symm
  rw [eq]
  have a := apply_grid A hr w h
  have b := apply_grid B hr w k
  have sw : NatFast C W := space_fast r w
  refine ⟨fun _ => (Nat.le_add_right ..).trans (Nat.le_add_left ..),
    output O w (a.word.mul b.word),?_⟩
  refine Can.factor (T:=fun x => q x+(q x+q x)) ?_ 3 (fun x => by
    change q x+(q x+q x) ≤ 3*q x
    omega)
  refine a.consume hr w (W:=fun x => W x + W x) (L:=fun x => q x+q x)
    (g:=grid (Equiv.refl (Fin r)) g) (sw.add sw) ?_
  intro Y E π e l
  refine (b.pull e).consume hr (w.pull e) (W:=W ∘ π) (L:=q ∘ π)
    (g:=fun y => grid (Equiv.refl (Fin r)) g (π y)) (e.nat sw) ?_
  intro Z H ρ t m
  exact run O hr ((w.pull e).pull t) ((l.pull t).mul m)

end BOne.Mix
