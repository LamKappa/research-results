import BOne.SingleEntry
import BOne.BatchSlots

/-! Copy all original targets to output address zero. No work
tape from an earlier call survives as an input to this transfer. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 12288
namespace BOne.Single
open Word3 Word3.Ram BOne.Arrays
variable {κ w : ℕ}
namespace Outer
variable (A : Child κ w) (short : Bool)

local notation "Q" => ctx A short

theorem dst : NatFast Q dest :=
  ((ptr A short).add (access A short).basic.length).add (.const _ 6)

theorem room : Fill.Free Q dest (A.storage Case.n Case.a) := by
  constructor
  · intro x D m r
    refine ⟨(Nat.le_add_right x.K _).trans (Nat.le_add_right ..),
      (Nat.le_add_right _ 6).trans r.slots⟩
  intro x D m u r f
  exact ⟨r.line,r.length,r.slots,(f _ (.inl (show 0 < dest x by unfold dest;omega))).trans r.base⟩

theorem end_at (x : V κ w) : count x ≤ A.storage Case.n Case.a x :=
  (A.program (access A false)).large x

theorem consumed {x : V κ w} {m : Store}
    (h : ∀ i, i < count x → m i = A.answer x.n x.a i) : x.a.answers m := by
  intro j
  have a : j.val < x.a.len := j.isLt
  have e (t : ℕ) (ht : t < 4) : m (4*j.val+t) = A.answer x.n x.a (4*j.val+t) :=
    h _ (by unfold count;omega)
  rw [h (4*j.val) (by unfold count;omega),e 1 (by decide),e 2 (by decide),e 3 (by decide)]
  exact A.answers x.ok j

def answer (x : V κ w) (_ : Device) (_ y : Store) := x.a.answers y

theorem send : Does Q count (fun x _ m y => ∀ i, i < count x → y i = m (dest x+i)) := by
  refine Word3.Resolve.send_all (access A short).basic.length (dst A short)
    (le_rfl : 2 ≤ 2) ?_
  intro x D y r
  refine ⟨(Nat.le_add_right x.K _).trans (Nat.le_add_right ..),?_,?_⟩
  · unfold dest;omega
  · rw [←Nat.add_assoc]
    exact (Nat.add_le_add_right (Nat.add_le_add_left (end_at A x) _) _).trans r.slots

theorem compiled : Does Q (A.time ∘ Case.n) answer := by
  have a := A.program (access A short)
  have p := a.code.at_base (dst A short) (room A short)
  have le (x : V κ w) : count x ≤ A.time x.n :=
    (A.limited (access A short) x).1.trans (A.bigger _)
  refine Window.repeat_two p ((send A short).widen (N:=A.time ∘ Case.n) le)
    (fun _ => rfl) (fun _ => rfl) (fun _ r => r.1) ?_
  intro x D m y z _ r t
  exact consumed A fun i hi => (t i hi).trans (r.2.2 ⟨i,hi⟩)

end Outer
end BOne.Single
