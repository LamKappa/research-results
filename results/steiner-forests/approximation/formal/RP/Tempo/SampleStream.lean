import RP.Tempo.Coupon
namespace Tempo.Coin
open Finset R85 R85.Orders Function
noncomputable section
variable {E V D : Type} [DecidableEq E] {g : Net V E D} {P F : Finset E}


theorem image {X Y : Type} (l : Lottery X) (f : X → Y) (j : ℕ) :
    (l.image f).readWord j=f (l.readWord j) := by
  induction l generalizing j with
  | leaf => rfl
  | roll t w ih =>
    rw [Lottery.image,Lottery.readWord,Lottery.readWord]
    exact ih _ _

abbrev State (E : Type) := Finset E × ℕ × Bool
def get (w : Menu E) (j : ℕ) := w.draw ⟨j % w.size,Nat.mod_lt _ w.size_pos⟩

def roll (w : Menu E) (P : Finset E) (j : ℕ) : State E :=
  match get w j with
  | none => (P ∪ w.stop,j,false)
  | some i => (P ∪ w.purchase i,j/w.size,true)

def step (k : R85.Program E) (s : State E) :=
  if s.2.2 then roll (k.book s.1) s.1 s.2.1 else s

def finish (k : R85.Program E) (s : State E) :=
  if s.2.2 then s.1 ∪ (k.book s.1).stop else s.1

theorem advance (k : R85.Program E) (n j : ℕ) (P : Finset E) :
    (k.random (n+1) P).readWord j =
      match get (k.book P) j with
      | none => (k.book P).stop
      | some i => k.pay P i ∪ (k.random n (k.nextSet P i)).readWord (j/(k.book P).size) := by
  rw [R85.Program.random,Lottery.readWord]
  unfold get Menu.size
  cases he : (k.book P).draw ⟨j % 2^bits (k.book P).count,Nat.mod_lt _ (k.book P).size_pos⟩ with
  | none => rfl
  | some i => exact image _ _ _

theorem trajectory (k : R85.Program E) (n j : ℕ) (P : Finset E) :
    finish k ((step k)^[n] (P,j,true))=P ∪ (k.random n P).readWord j := by
  induction n generalizing P j with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply,advance]
    change finish k ((step k)^[n] (roll (k.book P) P j))=_
    rw [roll]
    cases he : get (k.book P) j with
    | none =>
      have hs : step k (P ∪ (k.book P).stop,j,false)=(P ∪ (k.book P).stop,j,false) := rfl
      dsimp only
      rw [iterate_fixed hs];rfl
    | some i =>
      dsimp only
      rw [ih,union_assoc]

theorem remains (k : R85.Program E) (s : State E) (n : ℕ) :
    ((step k)^[n] s).2.1 ≤ s.2.1 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iterate_succ_apply',step]
    split
    · rw [roll]
      split
      · exact ih
      exact (Nat.div_le_self _ _).trans ih
    exact ih

end
end Tempo.Coin
