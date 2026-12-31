import BOne.ScatterLoop

/-! Reuse the shared table through one variable-price step.
The callback may update any subset of accumulator addresses. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 8500
namespace BOne.Arrays
open Word3 Word3.Ram
variable {X Y : Type} {C : Context X} {E : Context Y} {π : Y → X}
    {B N M S T W L : X → ℕ} {f g a : (x : X) → Fin (M x) → ℤ}

namespace Deposit
open Iter
variable {u : (x : X) → Fin (N x) → Fin (M x) → ℤ}
    {fee : (x : X) → Fin (N x) → ℕ}

variable (g₀ : Fill.Free C B (band M S))

def loop (g₀ : Fill.Free C B (band M S))
    (a : (x : X) → Fin (M x) → ℤ)
    (u : (x : X) → Fin (N x) → Fin (M x) → ℤ) :=
  turn N (M:=M) (S:=S) g₀ (previous a u)

theorem extension : Embeds (loop g₀ a u).stage
    (holding (mode C N) (B ∘ proj N) (old N (previous a u))) id := by
  refine ⟨fun _ => rfl,le_rfl,fun _ => rfl,?_⟩
  intro j D m h
  have r : State C B S (previous a u) j.1.1 D j.2 (j.1.2.val+1) m := h.1
  obtain ⟨l,b⟩ := g₀.place r.data
  exact ⟨⟨r.data,h.2⟩,l,(Nat.add_le_add_left (Nat.le_add_right ..) _).trans b,r.table⟩

theorem advance (room : ∀ {x D m}, C.ready x D m → C.first+2 ≤ C.fence x)
    (jobs : Jobs C S fee u) (n : NatFast C N) (b : NatFast C B) (ma : Small C a) :
    Does (loop g₀ a u).stage (Tour.paid N (chargeFor fee)) (loop g₀ a u).next := by
  have p := down (C:=C) (N:=N)
  have h := jobs p (fun j => j.1.2) (index n)
  have sm : Small (mode C N) (old N (previous a u)) := by
    obtain ⟨r,t⟩ := safe n ma (jobs.modest n)
    exact ⟨r,fun j => t _ _ j.1.2.isLt⟩
  have cmd := h.run (mode C N).self (p.nat b) (open_band g₀ room) _ sm
  apply ((cmd.extend (extension g₀ (a:=a) (u:=u))).widen
    (N:=Tour.paid N (chargeFor fee)) (fun j => (chargeAt fee j.1.1 j.1.2).symm.le)).imp
  intro j D m z hj r
  have g : State C B S (previous a u) j.1.1 D j.2 (j.1.2.val+1) m := hj.1
  refine ⟨⟨r.1.1,?_,?_⟩,r.1.2⟩
  · intro i l t
    exact (r.2.1 i (l.imp_left (fun v => v.trans_le (Nat.le_add_right ..))) t).trans
      (g.frame i l t)
  · intro i
    apply (r.2.2 i).trans
    change previous a u j.1.1 (j.1.2.val+1) i + u j.1.1 j.1.2 i =
      previous a u j.1.1 j.1.2.val i
    rw [previous,previous,later_add u _ j.1.2,add_assoc,add_comm (u _ _ _)]

end Deposit
end BOne.Arrays
