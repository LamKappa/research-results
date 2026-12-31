import BOne.ScatterRun
import BOne.OneUpdate

/-! Guards for the charged accumulator. A false record does not
require the program for the true branch to execute. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 8500
namespace BOne.Arrays
open Word3 Word3.Ram
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {B N M S T W L : X → ℕ} {f g a : (x : X) → Fin (M x) → ℤ}

variable {P : X → Prop} [DecidablePred P]

theorem Adds.cases (test : Tests C P)
    (yes : Adds (C.under P) (S ∘ Subtype.val) (T ∘ Subtype.val)
      (M:=M ∘ Subtype.val) (fun y => f y.val))
    (no : Adds (C.under fun x => ¬P x) (S ∘ Subtype.val) (T ∘ Subtype.val)
      (M:=M ∘ Subtype.val) (fun y => f y.val)) :
    Adds C S T f := by
  refine ⟨?_,?_⟩
  · obtain ⟨u,hu⟩ := yes.word
    obtain ⟨v,hv⟩ := no.word
    refine ⟨u+v,fun x i => ?_⟩
    by_cases e : P x
    · exact (hu ⟨x,e⟩ i).trans (raised (size_two _) (Nat.le_add_right ..))
    · exact (hv ⟨x,e⟩ i).trans (raised (size_two _) (Nat.le_add_left ..))
  intro Y E π e b hb r start sm
  have q : Tests (holding E b start) (fun y => P (π y)) :=
    (e.chain (forget _ _ _)).nat test
  refine branch q ?_ ?_ ?_
  · intro y D m u z h g
    exact ⟨g.1,fun j l a => (g.2.1 j l a).trans (h j l),g.2.2⟩
  · let a := E.enter (fun y => P (π y))
    exact yes.run (restrict e P) (a.nat hb) (restrict_free _ r) _ (sm.pull a)
  · let a := E.enter (fun y => ¬P (π y))
    exact no.run (restrict e (fun x => ¬P x)) (a.nat hb) (restrict_free _ r) _ (sm.pull a)

theorem Adds.guard (h : Adds C S T f) (test : Tests C P) :
    Adds C S (fun x => if P x then T x else 0) (M:=M)
      (fun x i => if P x then f x i else 0) := by
  refine Adds.cases test ?_ ?_
  · have e := C.enter P
    refine ((h.pull e).enlarge (W:=S ∘ Subtype.val) (fun _ => le_rfl) ?_).replace ?_
    · exact fun x => (ite_eq_left x.property).symm.le
    · exact fun x _ => (ite_eq_left x.property).symm
  · refine ((no_updates (C.under fun y => ¬P y) (M ∘ Subtype.val)).enlarge
      (fun _ => Nat.zero_le _) (fun _ => Nat.zero_le _)).replace ?_
    exact fun x _ => (ite_eq_right x.property).symm

theorem Adds.factor (h : Adds C S T f) (k : ℕ) (l : ∀ x, T x ≤ k*L x) : Adds C S L f := by
  refine ⟨h.word,?_⟩
  intro Y E π e b hb g x sm
  refine rescale (h.run e hb g x sm) ⟨k+1,fun y => ?_⟩
  apply le_trans _ (Nat.mul_le_mul_left (L (π y)+1) (fixed (bits_two _) (k+1)))
  apply (Nat.succ_le_succ (l _)).trans
  rw [Nat.mul_add,Nat.add_mul,Nat.mul_comm (L (π y)) k];omega

end BOne.Arrays
