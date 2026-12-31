import BOne.RowSweep
import BOne.Raised
import Word3.QuickChoice

/-! The row constructor invokes a uniform child program on every row.
Its cost accounts for the loop itself even when the child costs zero. -/
set_option autoImplicit false
set_option maxHeartbeats 620000
namespace BOne.Arrays
open Word3 Word3.Ram
variable {X : Type} {C : Context X} {N M S B T : X → ℕ}
  {f : (x : X) → Fin (N x) → Fin (M x) → ℤ}

def Rows (C : Context X) (S T : X → ℕ) {N M : X → ℕ}
    (f : (x : X) → Fin (N x) → Fin (M x) → ℤ) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
    ∀ j : (y : Y) → Fin (N (π y)), NatFast E (fun y => (j y).val) →
      Can E (S ∘ π) (T ∘ π) (N:=M ∘ π) (fun y => f (π y) (j y))

namespace Sweep

theorem finish {n m : ℕ} (h : Fin n → Fin m → ℤ) {u : Store} {b : ℕ}
    (a : ∀ j, Fill.Installed u (b+j.val*m) (h j)) :
    ∀ i : Fin (n*m), u (b+i.val) = h (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 := by
  intro i
  obtain ⟨⟨j,t⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [Equiv.symm_apply_apply]
  change u (b+(t.val+m*j.val)) = h j t
  rw [mul_comm m,add_comm t.val,←add_assoc]
  exact a j t

theorem body (g : Fill.Free C B (amount N M S)) (hb : NatFast C B)
    (room : ∀ {x D m}, C.ready x D m → C.first+2 ≤ C.fence x)
    (hn : NatFast C N) (hm : NatFast C M) (child : Rows C S T f) :
    Does C (fun x => N x*(T x+1)) (Done C B (amount N M S) (flatten f)) := by
  have e := inside f g
  have hi := (turn g f).index hn.word
  have rev : NatFast (turn g f).stage (fun j => j.1.2.rev.val) := by
    simp only [Fin.val_rev]
    exact (e.nat hn).sub (hi.add (.const _ 1))
  have base : NatFast (turn g f).stage (slot B M) := (e.nat hb).add (rev.mul (e.nat hm))
  have call := child e (fun j => j.1.2.rev) rev (turn g f).stage.self base (workspace f g room)
  have step : Does (turn g f).stage (fun j => T j.1.1) (turn g f).next := by
    apply call.imp
    intro j D m u _ r
    have old : State C B S f j.1.1 D j.2 (j.1.2.val+1) u := r.1.1
    refine ⟨⟨old.now,old.frame,?_⟩,r.1.2⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with h|h
    · have hy : j.1.2 = i.rev := Fin.ext h
      have h' : i = j.1.2.rev := by rw [hy,Fin.rev_rev]
      rw [h']
      exact r.2.2
    · exact old.previous i h
  apply ((turn g f).fixed (L:=T) hn step).imp
  intro x D m u _ r
  exact ⟨r.now,r.frame,finish (f x) fun j => r.previous j (Nat.zero_le _)⟩

end Sweep

theorem tile (hn : NatFast C N) (hm : NatFast C M) (child : Rows C S T f) :
    Can C (Sweep.amount N M S) (fun x => N x*(T x+1)) (flatten f) := by
  intro Y E π e b hb g
  have i := prev E (E.first+2)
  have l := e.chain i
  apply roomy (E.first+2)
  exact Sweep.body (N:=N ∘ π) (M:=M ∘ π) (S:=S ∘ π) (T:=T ∘ π)
    (f:=fun y => f (π y)) (enough_free g _) (i.nat hb) (fun r => r.2)
    (l.nat hn) (l.nat hm) fun ⦃_ _ _⦄ p => child (l.chain p)

end BOne.Arrays
