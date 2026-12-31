import BOne.PaintGrid

/-! The dense answer and the correction required for the same
choice of shifts, including repeated queries and zero weights. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8800
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Emitter
open Word3 Word3.Ram Seven BOne.Size BOne.Arrays
variable {p m : ℕ} [hp : Fact p.Prime] {X Y : Type} {B : Context X} {G : Context Y}
    {π : Y → X} {s : X → ℕ} {D : (x : X) → Seven.Data p m (s x)}
    {P : (x : X) → Certificate.Dye p m (s x)}

variable {J b n : ℕ} (T : Certificate p m J b)

def dense (D : Seven.Data p m n) (P : Certificate.Dye p m n)
    (i : Fin (card p m n)) : ℤ :=
  (T.book.encoding.blocks n).names.folded T.g (b*n)
    (D.vector P (target D P i)) (point D P i)

def debt (D : Seven.Data p m n) (P : Certificate.Dye p m n)
    (i : Fin (card p m n)) : ℤ :=
  ∑ d ∈ T.Active n, Names.gain T.g (b*n) d * (T.pane d).ledger D P (point D P i)

theorem subtract (hn : 0 < n) (D : Seven.Data p m n) (P : Certificate.Dye p m n)
    (i : Fin (card p m n)) :
    dense T D P i - debt T D P i = raw D i :=
  T.restore hn D P (loc ((numbering p m n).symm i)) (high ((numbering p m n).symm i))

end BOne.Emitter
