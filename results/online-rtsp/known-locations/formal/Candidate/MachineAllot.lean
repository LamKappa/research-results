import Candidate.VisitFields
import Candidate.PaymentBits
namespace OnlineRTSP.Bit
open Stack hiding Code
open Listing Enclose Deterministic Network
variable {I A B : Type} {N : I → Nat} {s : I → Expr} {f g : I → A} {t : I → Bool}
variable {p h X w x y q R b H r W : I → Rat}

variable {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool left : ∀ i, List (V i)} {o : ∀ i, V i} {d : ∀ i, Network.Space (V i)}
    {π : ∀ i, V i → Rat} {time delay K : I → Rat} {mode : I → Bool}
    {reads : I → Listing.Journal} {z : ∀ i, Refill.Payment (V i)}
    {out : ∀ i, Listing.Output (V i)}

theorem Calc.onRate {C : I → Type} [∀ i, Codec (C i)] {a b : ∀ i, C i}
    (x0 : Ready N s x) (y0 : Ready N s y) (l : Calc N s a) (r0 : Calc N s b) :
    Calc N s (fun i => if x i=y i then a i else b i) := by
  apply (Calc.ifThen (x0.ratEq y0) l r0).same
  intro i
  by_cases e : x i=y i <;> simp [e]

theorem Pool.blanketAction (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i)))
    (dates : Apply N s π) (root : Calc N s o) (jobs : Calc N s left) (now : Ready N s time)
    (total : Ready N s R) (clock : Ready N s b) (saved : Ready N s H) (size : Ready N s r) :
    Calc N s (fun i => blanketVisit (d i) (pool i) (o i) (π i) (left i)
      (time i) (R i) (b i) (H i) (r i)) :=
  (base.follow metric dates root jobs now (size.const false) (clock.ratDiv total)
    (size.const 0) size saved).uniformExit total clock size (base.quoted metric dates root jobs now) now

theorem Pool.allotment (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i)))
    (dates : Apply N s π) (root : Calc N s o) (jobs : Calc N s left) (now : Ready N s time)
    (total : Ready N s R) (clock : Ready N s b) (saved : Ready N s H) (size : Ready N s r)
    (terminal : Ready N s mode) (f : Book) (fuel n : Nat) :
    Calc N s (fun i => visitLoop f (d i) (pool i) (o i) (π i) fuel n (mode i) (left i)
      (time i) (R i) (b i) (H i) (r i)) := by
  induction fuel generalizing n left time R b H r mode with
  | zero =>
    have empty : Calc N s (fun i => ([] : Drive.Script (V i))) := PT.const now.input .tip
    have rest := terminal.pair (clock.pair (saved.pair ((saved.const (0:Rat)).pair
      (saved.const ([] : Listing.Journal)))))
    exact (now.calc.pair (empty.pair jobs)).pair rest.calc
  | succ k ih =>
    have lock := base.blanketAction metric dates root jobs now total clock saved size
    have z := now.const (0:Rat)
    have cut := (base.follow metric dates root jobs now (now.const false) z z size saved).skipExit
      total clock size
    have charge := base.quoted metric dates root jobs now
    let branch := fun i (c : Code) =>
      if c.tag=1 then
        visitLoop f (d i) (pool i) (o i) (π i) k n (locked c.j) (left i) (time i+(b i-Listing.pivot*R i))
          (R i) (Listing.pivot*R i) (nextCredit (b i) (H i) (R i)) (r i)
      else if c.tag=4 then
        let m := attemptHold (d i) (pool i) (o i) (π i) (left i) (time i) (R i) (b i) (H i) (r i) c
        let u := part c (R i) (b i) (r i)
        if m.2.1=r i then spentAll (b i) (r i) u m else
          prepend m (visitLoop f (d i) (pool i) (o i) (π i) k (n+1) false m.1.1.2.2 m.1.1.1
            (R i-m.2.1) (b i-u*r i) 0 (r i-m.2.1))
      else if 4<c.tag then chargeVisit (d i) (pool i) (o i) (π i) (left i)
        (time i) (R i) (b i) (H i) (r i) c
      else blanketVisit (d i) (pool i) (o i) (π i) (left i) (time i) (R i) (b i) (H i) (r i)
    have each (c : Code) : Calc N s (fun i => branch i c) := by
      have q0 := total.coverPart clock size c
      by_cases e : c.tag=1
      · have newB := (total.const Listing.pivot).ratMul total
        simp only [branch,ite_eq_left e]
        exact ih jobs (now.ratAdd (clock.ratSub newB)) total newB
          (z.ratMax ((saved.ratAdd newB).ratSub clock)) size (now.const (locked c.j)) n
      by_cases h : c.tag=4
      · have u := base.follow metric dates root jobs now (now.const true) q0 z size saved
        have w := u.snd.fst.use
        have a := ih u.fst.fst.snd.snd u.fst.fst.fst.use (total.ratSub w)
          (clock.ratSub (q0.ratMul size)) z (size.ratSub w) (now.const false) (n+1)
        apply (Calc.onRate w size (u.fullHold clock size q0) (u.prependVisit a)).same
        intro i;unfold branch;rw [ite_eq_right e,ite_eq_left h];rfl
      by_cases m : 4<c.tag
      · simp only [branch,ite_eq_right e,ite_eq_right h,ite_eq_left m]
        exact (base.follow metric dates root jobs now (now.const false) q0 (now.const c.a)
          size saved).continueExit total clock size charge now c
      · simp only [branch,ite_eq_right e,ite_eq_right h,ite_eq_right m];exact lock
    have choose := (total.actualOrder clock saved size charge f).cost branch each
    apply (Calc.ifThen terminal lock (Calc.ifThen (now.const (decide (n=holdLimit))) cut choose)).same
    intro i
    rw [visitLoop]
    simp only [decide_eq_true_eq,branch,cutoffVisit]

theorem Pool.allot (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i)))
    (dates : Apply N s π) (root : Calc N s o) (jobs : Calc N s left) (now : Ready N s time)
    (total : Ready N s R) (clock : Ready N s b) (saved : Ready N s H) (size : Ready N s r)
    (terminal : Ready N s mode) (f : Book) :
    Calc N s (fun i => Listing.allot f (d i) (pool i) (o i) (π i) (mode i) (left i)
      (time i) (R i) (b i) (H i) (r i)) :=
  base.allotment metric dates root jobs now total clock saved size terminal f _ _

end OnlineRTSP.Bit

