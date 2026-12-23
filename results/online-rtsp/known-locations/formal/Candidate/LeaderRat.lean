import Candidate.HeadKnown
import Candidate.VisitReplay
namespace OnlineRTSP.Bit
open Stack hiding Code
open Listing Enclose Deterministic Network HeadRule
variable {I A B : Type} {N : I → Nat} {s : I → Expr} {f g : I → A} {t : I → Bool}
variable {p h X w x y q R b H r W : I → Rat}

variable {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool left : ∀ i, List (V i)} {o : ∀ i, V i} {d : ∀ i, Network.Space (V i)}
    {π : ∀ i, V i → Rat} {time delay K : I → Rat} {mode : I → Bool}
    {reads : I → Listing.Journal} {z : ∀ i, Refill.Payment (V i)}
    {out : ∀ i, Listing.Output (V i)}
variable {a0 : ∀ i, Listing.Station (V i)} {stops : ∀ i, List (Listing.Station (V i))}
    {x0 y0 : ∀ i, V i} {active : I → Bool} {ep : ∀ i, Refill.Episode (V i)}
    {token : ∀ i, Listing.Trip (V i)} {parts : ∀ i, V i → List (V i)}
variable {leg : ∀ i, Leg (V i)} {frame0 : ∀ i, Listing.Record (V i)}
variable {gain : I → Rat} {episode : ∀ i, Refill.Episode (V i)}

theorem Ready.policyTerm (a : Ready N s X) :
    Ready N s (fun i => discountFactor (X i)) := by
  have line (k b : Rat) := ((a.const k).ratMul a).ratSub (a.const b)
  have x := line (56/100) (44/1000)
  have y := line (67/100) (76/1000)
  have z := line (68/100) (795/10000)
  exact (a.const (25/100:Rat)).ratMin ((a.const 0).ratMax (x.ratMax (y.ratMax z)))

theorem Ready.threshold (u : Ready N s p) (v : Ready N s X) :
    Ready N s (fun i => HeadRule.goal (p i) (X i)) :=
  u.ratSub ((u.expenseAt (u.const 0) 0).ratSub (v.policyTerm.ratMul u.squareValue))

theorem Ready.debit (u : Ready N s p) (v : Ready N s X) :
    Ready N s (fun i => HeadRule.step (p i) (X i)) :=
  (u.ratMin v).ratDiv (u.const 192)

theorem Ready.liquid (u : Ready N s p) (v : Ready N s X) (k : Nat) :
    Ready N s (fun i => HeadRule.remaining (p i) (HeadRule.step (p i) (X i)) k) :=
  u.ratSub ((u.const (k:Rat)).ratMul (u.debit v))

theorem Ready.normalizedQuote (a : Ready N s R) (v : Ready N s X) (g0 : Ready N s gain)
    (rate : Ready N s W) :
    Ready N s (fun i => HeadRule.price (R i) (X i) (gain i) (W i)) :=
  (rate.ratMin ((v.ratSub g0).ratMul a)).ratDiv a

theorem Ready.netAward (u : Ready N s p) (v : Ready N s X) (g0 : Ready N s gain)
    (rate : Ready N s w) :
    Ready N s (fun i => HeadRule.increase (HeadRule.step (p i) (X i)) (X i-gain i) (w i)) :=
  let d := u.debit v
  (u.const 0).ratMax (d.ratSub ((((u.const 2).ratMul d).ratMul rate).ratDiv (v.ratSub g0)))

theorem Ready.offerExit (y : Ready N s X) (clock : Ready N s b)
    (rate : Ready N s w) (j : Nat) :
    Ready N s (fun i => HeadRule.proposal j (X i) (b i) (w i)) := by
  have z := (clock.ratDiv y).ratMin (y.const (1/2:Rat))
  have extra := (y.const 0).ratMax (clock.ratSub (y.ratDiv (y.const 2)))
  by_cases e : j=7
  · simp only [HeadRule.proposal,ite_eq_left e]
    exact rate.ratSub extra
  · simp only [HeadRule.proposal,ite_eq_right e]
    exact (y.ratMul (z.ratSub (z.expenseAt (z.const 0) j))).ratAdd
      (((y.const (row j).price).ratMul z).ratMul (rate.ratSub extra))

theorem FiniteChoice.whichSome (l : List Nat) (test : I → Nat → Bool)
    (u : ∀ a, Ready N s (fun i => test i a)) :
    FiniteChoice N s (fun i => l.find? (test i)) := by
  induction l with
  | nil => exact .fixed none
  | cons x l ih =>
    apply (FiniteChoice.choose (u x) (.fixed (some x)) ih).same
    intro i;rw [List.find?];cases test i x <;> rfl

theorem Ready.chooseExit (u : Ready N s p) (v : Ready N s X) (g0 : Ready N s gain)
    (rate : Ready N s w) (k : Nat) :
    FiniteChoice N s (fun i => HeadRule.choose (p i) (X i) k (gain i) (w i)) := by
  have y := (v.const 1).ratSub v
  have t := u.threshold v
  have b := u.liquid v k
  exact FiniteChoice.whichSome HeadRule.axes
    (fun i j => decide (HeadRule.goal (p i) (X i)≤gain i+HeadRule.proposal j (1-X i)
      (HeadRule.remaining (p i) (HeadRule.step (p i) (X i)) k) (w i)))
    (fun j => t.ratLe (g0.ratAdd (y.offerExit b rate j)))

end OnlineRTSP.Bit

