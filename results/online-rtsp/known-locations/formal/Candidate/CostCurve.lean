import Candidate.FiniteChoice
namespace OnlineRTSP.Bit
open Stack hiding Code
open Listing Enclose Deterministic 
variable {I A B : Type} {N : I → Nat} {s : I → Expr} {f g : I → A} {t : I → Bool}
variable {p h X w x y q R b H r W : I → Rat}


theorem Ready.squareValue (a : Ready N s x) : Ready N s (fun i => sq (x i)) :=
  a.ratMul a

theorem Ready.feeList (a : Ready N s p) (l : List (Rat×Rat)) :
    Ready N s (fun i => Listing.fees l (p i)) := by
  induction l with
  | nil => exact a.const (0:Rat)
  | cons z l ih =>
    have one := (a.const (0:Rat)).ratMax (a.ratSub (a.const z.1))
    exact ((a.const z.2).ratMul one.squareValue).ratAdd ih

theorem Ready.once (a : Ready N s p) (m : Model) :
    Ready N s (fun i => Listing.flat m (p i)) :=
  (((((a.const m.base.k).ratMul a).ratAdd (a.const m.base.b)).ratMul a).ratAdd
    (a.const m.base.c)).ratAdd (a.feeList m.pieces)

theorem Ready.expenseAt (a : Ready N s p) (l : Ready N s X) (j : Nat) :
    Ready N s (fun i => loss j (p i) (X i)) := by
  have r : Ready N s (fun i => if j=5 then X i*(s1+s2*X i)*sq (p i) else 0) := by
    by_cases z : j=5
    · simp only [ite_eq_left z]
      exact (l.ratMul ((l.const s1).ratAdd ((l.const s2).ratMul l))).ratMul a.squareValue
    · simp only [ite_eq_right z];exact a.const _
  exact (a.once (row j)).ratSub r

theorem Ready.valueAt (a : Ready N s p) (prev : Ready N s h) (l : Ready N s X) (j : Nat) :
    Ready N s (fun i => guarantee j (p i) (h i) (X i)) :=
  (a.ratSub (a.expenseAt l j)).ratAdd (((a.const (row j).price).ratMul a).ratMul prev)

theorem Ready.bestIndex (a : Ready N s p) (prev : Ready N s h) (l : Ready N s X) :
    FiniteChoice N s (fun i => Listing.winner (p i) (h i) (X i)) :=
  FiniteChoice.cheapestOn _ _ (fun i j => -guarantee j (p i) (h i) (X i))
    (fun j => (a.valueAt prev l j).ratNeg)

theorem Ready.bestValue (a : Ready N s p) (prev : Ready N s h) (l : Ready N s X) :
    Ready N s (fun i => Listing.best (p i) (h i) (X i)) :=
  ((a.bestIndex prev l).cost (fun i j => guarantee j (p i) (h i) (X i))
    (fun j => (a.valueAt prev l j).calc)).use

theorem Ready.delayValue (a : Ready N s p) (prev : Ready N s h)
    (l : Ready N s X) (j : Nat) (flag : Bool) :
    Ready N s (fun i => askWait j (p i) (h i) (X i) flag) := by
  have k := a.const Listing.pivot
  cases flag
  · exact k.valueAt (a.const 0) l j
  · exact k.valueAt ((prev.ratAdd k).ratSub a) l j

theorem Ready.portion (a : Ready N s p) (l : Ready N s X) (c : Code) :
    Ready N s (fun i => c.q (p i) (X i)) := by
  have k := a.const c.t
  by_cases t : c.tag=6
  · simp only [Code.q,ite_eq_left t]
    exact k.ratAdd ((a.ratSub k).ratDiv l)
  by_cases w : c.tag=7
  · simp only [Code.q,ite_eq_right t,ite_eq_left w];exact k.ratMul a
  · simp only [Code.q,ite_eq_right t,ite_eq_right w];exact k

theorem Ready.defray (a : Ready N s b) (c : Ready N s R) :
    Ready N s (fun i => delayed (b i) (R i)) := a.ratMin (c.ratDiv (a.const 2))

theorem Ready.normalRate (q0 : Ready N s q) :
    Ready N s (fun i => Refill.rate (q i)) :=
  ((q0.const 2).ratMul q0).ratMin (q0.ratAdd (q0.const (1/2:Rat)))

theorem Ready.chordAt (a : Ready N s p) (l : Ready N s X) (q0 : Ready N s q)
    (v : Ready N s w) : Ready N s (fun i => chordQuote (p i) (X i) (q i) (w i)) := by
  have d := q0.ratMul l
  have u := a.ratSub d
  have r := (a.const 1).ratSub d
  have c := d.ratAdd (u.expenseAt l 5)
  have j := r.ratMul ((u.ratDiv r).expenseAt ((l.ratSub d).ratDiv r) 5)
  exact (a.ratSub j).ratAdd ((j.ratSub c).ratMul ((q0.normalRate.ratMul v).ratDiv q0))

end OnlineRTSP.Bit

