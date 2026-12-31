import BOne.RectRun
import BOne.OneWord
import BOne.CompactRun

/-! For one fixed output prefix of a trial score, contract the
input, transform the suffix and dot it with the actual score vector. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 8900
set_option synthInstance.maxSize 12288
namespace BOne.Tile
open Word3 Word3.Ram Word3.Stream BOne.Arrays
variable {X A U : Type} [Fintype A] [Fintype U] [Nonempty A] [Nonempty U]
    {C : Context X} {a c : X → ℕ} {r : ℕ} (M : U → A → ℤ)
    {f : (x : X) → (Fin (a x+c x) → A) → ℤ}
    {g : (x : X) → (Fin (a x+c x) → U) → ℤ}
    {z : (x : X) → Fin (a x) → U}

def localDot {m n : ℕ} (f : (Fin (m+n) → A) → ℤ) (g : (Fin (m+n) → U) → ℤ) (z : Fin m → U) :=
  ∑ j : Fin n → U, g (Fin.append z j) * axisSum M (shorten M z f) j

omit [Nonempty A] in
theorem partial_dot (w : Width C a) (l : Width C c) (h : Series C (N:=a) z)
    (b : Access C (fun x => a x+c x) g)
    (v : Access C c (fun x => axisSum M (shorten M (z x) (f x)))) :
    Scalar C (fun _ => 1) (fun x => Fintype.card U^c x+1)
      (fun x => localDot M (f x) (g x) (z x)) := by
  refine scalar (L:=fun x => Fintype.card U^c x) ?_
  intro Y E π e
  have r : Access E (c ∘ π) (fun y j => g (π y) (Fin.append (z (π y)) j)) := by
    intro Z H ρ i j hj
    have m := e.chain i
    exact b m _ ((h.pull m).append hj (m.nat w.read))
  exact r.dot (v.pull e) (Fintype.equivFin U) Fintype.card_pos (l.pull e)

end BOne.Tile
