import BOne.ShortTile

/-! Pay for the compressed input and the compact output only
inside the chosen output-prefix batch. -/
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

def tileSpace (A : Type) [Fintype A] (r : ℕ) (c : X → ℕ) (x : X) :=
  (1+3*r^c x) + Fintype.card A ^ c x
def tileTime (A U : Type) [Fintype A] [Fintype U] (r : ℕ) (a c : X → ℕ) (x : X) :=
  Fintype.card A ^ (a x+c x) + (r^c x + (Fintype.card U ^ c x + 1))

theorem one (ha : Fintype.card A ≤ r) (hu : Fintype.card U ≤ r)
    (w : Width C a) (l : Width C c) (h : Series C (N:=a) z)
    (b : Access C (fun x => a x+c x) f) (p : Access C (fun x => a x+c x) g) :
    Scalar C (tileSpace A r c) (tileTime A U r a c) (fun x => localDot M (f x) (g x) (z x)) := by
  have j := compact M (Fintype.equivFin A) Fintype.card_pos w l h b
  have hw := (NatFast.const C 1).add ((NatFast.const C 3).mul (l.capacity r))
  refine j.use Fintype.card_pos l (W:=fun x => 1+3*r^c x)
    (L:=fun x => r^c x+(Fintype.card U^c x+1)) hw ?_
  intro Y E π e read
  have t := rect_upper M (Fintype.equivFin U) Fintype.card_pos (l.pull e) read ha hu
  refine t.use Fintype.card_pos (l.pull e) (W:=fun _ => 1)
    (L:=fun y => Fintype.card U^c (π y)+1) (NatFast.const E 1) ?_
  intro Z H ρ i val
  have u := e.chain i
  exact partial_dot (f:=fun x => f (π (ρ x))) M (w.pull u) (l.pull u) (h.pull u) (p.pull u) val

end BOne.Tile
