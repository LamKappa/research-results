import Candidate.LeaderRat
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

theorem Calc.onTest {C : I → Type} [∀ i, Codec (C i)] {a b : ∀ i, C i}
    (p : I → Prop) [∀ i, Decidable (p i)] (test : Ready N s (fun i => decide (p i)))
    (l : Calc N s a) (r0 : Calc N s b) :
    Calc N s (fun i => if p i then a i else b i) := by
  apply (Calc.ifThen test l r0).same
  intro i;by_cases e : p i <;> simp [e]

theorem Pool.singleArc (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i)))
    (dates : Apply N s π) (root : Calc N s o) (jobs : Calc N s left) (now : Ready N s time)
    (total : Ready N s R) (u : Ready N s p) (v : Ready N s X) (saved : Ready N s gain) :
    Calc N s (fun i => HeadRule.segment (d i) (pool i) (o i) (π i) (left i) (time i)
      (R i) (p i) (X i) (gain i)) := by
  have w := total.normalizedQuote v saved (base.quoted metric dates root jobs now)
  have fee := (u.netAward v saved w).ratMul total
  have when0 := (u.const 0).ratLt fee
  have step := u.debit v
  have share := step.ratDiv (v.ratSub saved)
  have trial := base.tryFill metric dates root jobs now (u.const false) share
  have nil : Calc N s (fun i => ([] : List (V i))) := PT.const u.input .tip
  exact base.perform metric root now (step.ratMul total)
    (Calc.onTest (fun i => 0<HeadRule.stepFee (R i) (p i) (X i) (gain i)
      (Refill.quote (d i) (pool i) (o i) (left i) (π i) (time i))) when0 trial (nil.pair jobs))

omit dv fv in
theorem Calc.wrapLater (a : Calc N s episode) (h : Ready N s H) (b : Calc N s out) :
    Calc N s (fun i => addVisit (episode i) (H i) (out i)) := by
  have credit := h.ratAdd b.snd.snd.snd.snd.fst.use
  have line := a.snd.fst.append b.fst.snd.fst
  have y := b.snd.snd.snd.fst.pair (credit.calc.pair b.snd.snd.snd.snd.snd)
  exact (b.fst.fst.pair (line.pair b.fst.snd.snd)).pair
    (b.snd.fst.pair (b.snd.snd.fst.pair y))

omit dv fv in
theorem Calc.headWait (jobs : Calc N s left) (t : Ready N s time) (T : Ready N s R)
    (u : Ready N s p) (v : Ready N s X) (k : Nat) :
    Calc N s (fun i => waitHere (left i) (time i) (R i) (p i) (X i) k) := by
  have end0 := t.ratAdd ((u.liquid v k).ratMul T)
  have empty : Calc N s (fun i => ([] : Drive.Script (V i))) := PT.const t.input .tip
  exact (end0.calc.pair (empty.pair jobs)).pair
    (t.const (true,(0:Rat),(0:Rat),(0:Rat),([]:Listing.Journal))).calc

omit dv fv in
theorem Calc.headExit (jobs : Calc N s left) (t : Ready N s time) (T : Ready N s R)
    (u : Ready N s p) (v : Ready N s X) (saved : Ready N s gain) (w : Ready N s W) (k j : Nat) :
    Calc N s (fun i => leaveHere (left i) (time i) (R i) (p i) (X i) (gain i) (W i) k j) := by
  have B := (u.liquid v k).ratMul T
  have Y := ((t.const 1).ratSub v).ratMul T
  have C := B.defray Y
  have K := (t.const 0).ratMax (((w.ratMin ((v.ratSub saved).ratMul T)).ratSub B).ratAdd C)
  have ts := t.ratAdd (B.ratSub C)
  have empty : Calc N s (fun i => ([] : Drive.Script (V i))) := PT.const t.input .tip
  have book := (B.pair (t.pair w)).cons (t.const [])
  have bits := (t.const (locked j)).pair (C.pair (K.pair ((t.const (0:Rat)).pair book)))
  exact (ts.calc.pair (empty.pair jobs)).pair bits.calc

theorem Pool.headMove (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i)))
    (dates : Apply N s π) (root : Calc N s o) (jobs : Calc N s left) (now : Ready N s time)
    (total : Ready N s R) (u : Ready N s p) (v : Ready N s X) (saved : Ready N s gain) (n k : Nat) :
    Calc N s (fun i => decision (d i) (pool i) (o i) (π i) (R i) (p i) (X i)
      n k (gain i) (left i) (time i)) := by
  induction n generalizing k gain left time with
  | zero => exact jobs.headWait now total u v k
  | succ n ih =>
    have W := base.quoted metric dates root jobs now
    have read := total.normalizedQuote v saved W
    have found := u.chooseExit v saved read k
    let option := fun (i : I) (s : Option Nat) =>
      match s with
      | some j => leaveHere (left i) (time i) (R i) (p i) (X i) (gain i)
          (Refill.quote (d i) (pool i) (o i) (left i) (π i) (time i)) k j
      | none =>
        let w := HeadRule.price (R i) (X i) (gain i) (Refill.quote (d i) (pool i) (o i) (left i) (π i) (time i))
        let z := HeadRule.segment (d i) (pool i) (o i) (π i) (left i) (time i) (R i) (p i) (X i) (gain i)
        let h := HeadRule.increase (HeadRule.step (p i) (X i)) (X i-gain i) w
        addVisit z (h*R i) (decision (d i) (pool i) (o i) (π i) (R i) (p i) (X i)
          n (k+1) (gain i+h) z.2.2 z.1)
    have each (a : Option Nat) : Calc N s (fun i => option i a) := by
      cases a with
      | some j => exact jobs.headExit now total u v saved W k j
      | none =>
        have z := base.singleArc metric dates root jobs now total u v saved
        have h := u.netAward v saved read
        exact z.wrapLater (h.ratMul total) (ih z.snd.snd z.fst.use (saved.ratAdd h) (k+1))
    apply (Calc.onTest (fun i => HeadRule.goal (p i) (X i)≤gain i) ((u.threshold v).ratLe saved) (jobs.headWait now total u v k)
      (found.cost option each)).same
    intro i
    rw [decision]
    split
    · rfl
    · dsimp only [option,HeadRule.next,stepFee]
      cases HeadRule.choose (p i) (X i) k (gain i)
        (HeadRule.price (R i) (X i) (gain i) (Refill.quote (d i) (pool i) (o i) (left i) (π i) (time i))) <;>
        rfl

end OnlineRTSP.Bit

