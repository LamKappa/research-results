import BOne.SavedVec
import Word3.KronAlgebra

/-! Construct contiguous rows from a single reusable subprogram.
The descending counter is reversed before issuing a call. Low addresses
are written first, so the later temporary band cannot corrupt them. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
namespace BOne.Arrays
open Word3 Word3.Ram
variable {X : Type} {C : Context X} {N M S B : X → ℕ}

def flatten (f : (x : X) → Fin (N x) → Fin (M x) → ℤ) (x : X)
    (i : Fin (N x*M x)) := f x (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

namespace Sweep

def amount (N M S : X → ℕ) (x : X) := N x*M x+S x
def slot (B M : X → ℕ) {N : X → ℕ} (j : Tour.Index N) :=
  B j.1.1 + j.1.2.rev.val*M j.1.1

structure State (C : Context X) (B S : X → ℕ) {N M : X → ℕ}
    (f : (x : X) → Fin (N x) → Fin (M x) → ℤ)
    (x : X) (D : Device) (m : Store) (i : ℕ) (u : Store) : Prop where
  now : C.ready x D u
  frame : Fill.Frame C B (amount N M S) x m u
  previous : ∀ j : Fin (N x), i ≤ j.rev.val → Fill.Installed u (B x+j.val*M x) (f x j)

variable (f : (x : X) → Fin (N x) → Fin (M x) → ℤ)
  (g : Fill.Free C B (amount N M S))

def turn (g : Fill.Free C B (amount N M S))
    (f : (x : X) → Fin (N x) → Fin (M x) → ℤ) : Tour C N where
  state := State C B S f
  change := by
    intro x D m i y z h e
    have a := (g.place h.now).1
    refine ⟨C.stable h.now e,fun j l r => (e _ l).trans (h.frame j l r),?_⟩
    exact fun j hj t => (e _ (.inr (by omega))).trans (h.previous j hj t)
  start := fun h e => ⟨C.stable h e,fun j hj _ => e j hj,
    fun j hj => (Nat.not_le.mpr j.rev.isLt hj).elim⟩

theorem inside : Embeds (turn g f).stage C (fun j => j.1.1) :=
  (turn g f).inside fun h => h.now

theorem bound (i : Tour.Index N) :
    slot B M i + S i.1.1 ≤ B i.1.1+amount N M S i.1.1 := by
  unfold slot amount
  have := Nat.mul_le_mul_right (M i.1.1) i.1.2.rev.isLt.le
  omega

theorem workspace (room : ∀ {x D m}, C.ready x D m → C.first+2 ≤ C.fence x) : Fill.Free (turn g f).stage (slot B M) (fun i => S i.1.1) := by
  constructor
  · intro i D y h
    obtain ⟨a,b⟩ := g.place h.1.now
    exact ⟨a.trans (Nat.le_add_right ..),(bound _).trans b⟩
  intro i D m u h gap
  rcases i with ⟨⟨x,i⟩,r⟩
  change Keep m u (B x+i.rev.val*M x) (B x+i.rev.val*M x+S x) at gap
  have hist : State C B S f x D r (i.val+1) m := h.1
  have a := g.place hist.now
  have lim : B x+i.rev.val*M x+S x ≤ B x+amount N M S x :=
    bound (N:=N) (B:=B) (M:=M) (S:=S) (⟨x,i⟩,r)
  have old := gap.expand (Nat.le_add_right ..) lim
  have control : C.first+2 ≤ B x := (room hist.now).trans a.1
  refine ⟨⟨g.keep hist.now old,fun j l r => (old _ r).trans (hist.frame j l r),?_⟩,
    (gap _ (.inl (show C.first < B x+i.rev.val*M x by omega))).trans h.2.1,
    (gap _ (.inl (show C.first+1 < B x+i.rev.val*M x by omega))).trans h.2.2⟩
  intro j hj t
  change i.val+1 ≤ j.rev.val at hj
  change Fin (M x) at t
  have ht : j.val < i.rev.val := by
    change j < i.rev
    rw [← Fin.rev_lt_rev,Fin.rev_rev];exact hj
  have hit := Kron.block_lt ht t.isLt
  have hv : B x+j.val*M x+t.val < B x+i.rev.val*M x := by omega
  exact (gap _ (.inl hv)).trans (hist.previous j hj t)

end Sweep
end BOne.Arrays
