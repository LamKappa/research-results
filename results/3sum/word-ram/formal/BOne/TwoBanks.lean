import BOne.PaidUse
import BOne.RectRun
import BOne.RankSlice

/-! One frequency-major bank of transformed suffixes, followed
by one suffix-major bank of inverse transforms. The padded suffixes
are retained at full rank width. The ambient alphabet never pads
the rank prefix. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 8192
namespace BOne.Prefix
open Word3 Word3.Ram Word3.Kron Word3.IntegerTable BOne.Arrays
variable {X A U F D : Type} [Fintype A] [Nonempty A]
  [Fintype F] [Nonempty F] [Fintype D] [Nonempty D]
  {r : ℕ} {C : Context X} {a b d : X → ℕ} (S : Square A U A r) (Q : D → F → ℤ)
  {t : (x : X) → Index r (a x)}
  {u v : (x : X) → (Fin (d x) → F) → (Fin (a x+b x) → A) → ℤ}

def slab {a b d : X → ℕ} (t : (x : X) → Index r (a x))
    (u v : (x : X) → (Fin (d x) → F) → (Fin (a x+b x) → A) → ℤ)
    (x : X) (i : Fin (d x) → F) : Vec r (b x) :=
  combined S (t x) (u x i) (v x i)

def back {b d : X → ℕ} (m : (x : X) → (Fin (d x) → F) → Vec r (b x))
    (x : X) (i : Index r (b x)) (z : Fin (d x) → D) :=
  Stream.axisSum Q (fun y => m x y i) z

def entries (F : Type) [Fintype F] (d : X → ℕ) (x : X) := Fintype.card F ^ d x

theorem slab_bank (hr : 0 < r) (w : Width C a) (l : Width C b) (p : Width C d)
    (z : Series C (N:=a) t) (h : BiRead C d (fun x => a x+b x) u)
    (g : BiRead C d (fun x => a x+b x) v)
    (cap : ∀ x, Fintype.card A ^ (a x+b x) ≤ r^b x) :
    Bank C (Fintype.equivFin F) (Equiv.refl (Fin r)) d b (Mix.axis r b) 8 (slab S t u v) := by
  refine Arrays.build _ Fintype.card_pos hr p l (fun _ => le_rfl) ?_
  intro Y E π e i hi
  exact can_run S (Fintype.equivFin A) Fintype.card_pos hr (w.pull e) (l.pull e)
    (z.pull e) ((h.pull e).fix hi) ((g.pull e).fix hi) (fun _ => cap _)

theorem back_bank (hr : 0 < r) (q : Fintype.card D ≤ Fintype.card F)
    (l : Width C b) (p : Width C d)
    {m : (x : X) → (Fin (d x) → F) → Vec r (b x)}
    (h : BiRead C d b (B:=Fin r) m) :
    Bank C (Equiv.refl (Fin r)) (Fintype.equivFin D) b d (entries F d) 3 (back Q m) := by
  refine Arrays.build _ hr Fintype.card_pos l p (fun _ => Nat.pow_le_pow_left q _) ?_
  intro Y E π e i hi
  exact rect_upper Q (Fintype.equivFin D) Fintype.card_pos (p.pull e)
    ((h.flip.pull e).fix hi) le_rfl q

end BOne.Prefix
