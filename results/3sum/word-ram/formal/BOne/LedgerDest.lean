import BOne.JoinBudget

/-! Map a physical receiver back to the unique output position.
Many words can have the same decoding. The selected-word tests
below prevent these aliases from being counted twice. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Join
open Word3 Word3.Ram BOne.Seven BOne.Size BOne.Arrays BOne.Emitter BOne.Screen Finset
variable {p m J b n : ℕ} [hp : Fact p.Prime] (T : Certificate p m J b)

abbrev PhysicalWord (p m n : ℕ) := Fin n → Atom p m
def dest (q : Certificate.PointAxis p m n) := numbering p m n (pack q.1.1 q.2)

theorem dest_point (D : Seven.Data p m n) (P : Certificate.Dye p m n)
    (i : Fin (card p m n)) : dest (point D P i) = i :=
  (numbering p m n).apply_symm_apply i

def localTest (d : GAlphabet p m J) (w : Atom p m) :=
  let R := T.book.encoding
  w = R.put (R.get w) ∧ R.accept d (R.get w)

def selected (d : ShiftWord p m J n) (w : PhysicalWord p m n) :=
  ∀ i, localTest T (d i) (w i)

theorem exact_selection (d : ShiftWord p m J n) (w : PhysicalWord p m n) :
    selected T d w ↔
      w = (T.book.encoding.blocks n).put (Screen.decode T.book w) ∧
        (T.book.encoding.blocks n).accept d (Screen.decode T.book w) := by
  simp only [selected,localTest,Screen.decode,Encoding.accept,Encoding.supplier,
    Encoding.blocks,funext_iff,Pi.add_apply,forall_and]
  rfl

variable (D : Seven.Data p m n) (P : Certificate.Dye p m n)
    (d : ShiftWord p m J n) (w : PhysicalWord p m n) (i : Fin (card p m n))

theorem recover (h : viable T.book D P w) :
    point D P (dest (Screen.decode T.book w)) = Screen.decode T.book w := by
  rw [dest,point,Equiv.symm_apply_apply]
  exact Prod.ext (Prod.ext rfl h.2.symm) rfl

theorem seen_at (h : w = (T.book.encoding.blocks n).put (point D P i)) :
    viable T.book D P w ∧ Screen.decode T.book w = point D P i := by
  have e : Screen.decode T.book w = point D P i :=
    (congrArg (T.book.encoding.blocks n).get h).trans ((T.book.encoding.blocks n).left _)
  exact ⟨⟨h.symm ▸ good_put T.book _,by rw [e];rfl⟩,e⟩

theorem deliver :
    viable T.book D P w ∧ selected T d w ∧ i = dest (Screen.decode T.book w) ↔
      w = (T.book.encoding.blocks n).put (point D P i) ∧
        (T.book.encoding.blocks n).accept d (point D P i) := by
  rw [exact_selection]
  constructor
  · rintro ⟨p,u,rfl⟩
    rw [recover T D P w p]
    exact u
  · rintro ⟨p,u⟩
    obtain ⟨a,c⟩ := seen_at T D P w i p
    rw [c,dest_point]
    exact ⟨a,⟨p,u⟩,rfl⟩

end BOne.Join
