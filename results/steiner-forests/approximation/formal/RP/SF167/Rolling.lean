import RP.SF167.Orders
/-! The final deterministic batch computation. Each selected coordinate
is stored before processing the next one. The order and tie rule are
the same as the mathematical iteration in Coordinate. -/
namespace R67.Jobs
open Finset
variable {I : Type} [DecidableEq I] (f : (I → ℚ) → ℚ) (z : I → ℚ)

@[noinline] def writes : List I → List (I × ℚ) → List (I × ℚ)
  | [],a => a
  | i::l,a =>
    let t := Tickets.read z a
    let value := if f (Function.update t i 0) ≤ f (Function.update t i 1) then 0 else 1
    writes l ((i,value)::a)

theorem length (l : List I) (a : List (I × ℚ)) :
    (writes f z l a).length=l.length+a.length := by
  induction l generalizing a with
  | nil => simp [writes]
  | cons i l ih => rw [writes,ih,List.length_cons,List.length_cons];omega

theorem after_one (a : List (I × ℚ)) (i : I) (v : ℚ) :
    Tickets.read z ((i,v)::a)=Function.update (Tickets.read z a) i v := by
  funext j
  by_cases h : j=i
  · subst j
    simp [Tickets.read]
  simp [Tickets.read,h]

theorem agrees (l : List I) (a : List (I × ℚ)) :
    Tickets.read z (writes f z l a) = corners f l (Tickets.read z a) := by
  induction l generalizing a with
  | nil => rw [writes,corners]
  | cons i l ih =>
    rw [writes,ih,corners,after_one,pin]
    split <;> rfl

variable [QCode I] [Fintype I]
def rounded := Tickets.read z (writes f z (univ : Finset I).serial [])

theorem same : rounded f z = roundPublic f z := by
  rw [rounded,agrees,roundPublic]
  rfl

theorem work :
    (writes f z (univ : Finset I).serial []).length = Fintype.card I := by
  simp [length]

end R67.Jobs
