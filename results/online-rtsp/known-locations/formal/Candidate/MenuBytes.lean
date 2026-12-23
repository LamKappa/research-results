import Candidate.ChargeBytes
namespace OnlineRTSP.Bit
open Stack hiding Code
open Listing Enclose Deterministic 
variable {I A B : Type} {N : I → Nat} {s : I → Expr} {f g : I → A} {t : I → Bool}
variable {p h X w x y q R b H r W : I → Rat}


theorem Ready.pickFrom (a : Ready N s p) (prev : Ready N s h) (l : Ready N s X)
    (v : Ready N s w) (m : List Code) :
    FiniteChoice N s (fun i => Listing.pick m (p i) (h i) (X i) (w i)) := by
  have k := a.bestValue prev l
  have test := FiniteChoice.locate m settles (fun i c => decide
    (Listing.best (p i) (h i) (X i)<c.value (p i) (h i) (X i) (w i)))
    (fun c => k.ratLt (a.codeValue prev l v c))
  apply (FiniteChoice.choose (a.ratLe prev) (.fixed settles) test).same
  intro i;simp only [decide_eq_true_eq,Listing.pick]

theorem Ready.pickAction (a : Ready N s p) (prev : Ready N s h) (l : Ready N s X)
    (v : Ready N s w) (f : Book) :
    FiniteChoice N s (fun i => Enclose.select f (p i) (h i) (X i) (w i)) := by
  have k := (a.bestIndex prev l).thenChoose
    (fun i j => (f j).find (p i) (X i) initialBox) (fun j => a.schedule l (f j) initialBox)
  exact k.thenChoose (fun i m => Listing.pick m (p i) (h i) (X i) (w i)) (a.pickFrom prev l v)

theorem Ready.actualOrder (total : Ready N s R) (clock : Ready N s b) (saved : Ready N s H)
    (size : Ready N s r) (read : Ready N s W) (f : Book) :
    FiniteChoice N s (fun i => Listing.order f (R i) (b i) (H i) (r i) (W i)) :=
  (clock.ratDiv total).pickAction (saved.ratDiv total) (size.ratDiv total)
    ((read.ratMin size).ratDiv size) f

theorem Ready.coverPart (total : Ready N s R) (clock : Ready N s b)
    (size : Ready N s r) (c : Code) :
    Ready N s (fun i => part c (R i) (b i) (r i)) :=
  (clock.ratDiv total).portion (size.ratDiv total) c

end OnlineRTSP.Bit

