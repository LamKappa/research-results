import Candidate.MenuBytes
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

theorem Ready.recordedAt (v : Ready N s b) (a : Ready N s time) (q0 : Ready N s W)
    (r0 : Ready N s reads) :
    Ready N s (fun i => bookExit (b i) (time i) (W i) (reads i)) := by
  have u := r0.mapWith (fun i e => (b i-e.1,e.2))
    (fun x ctx => ((v.pull Member.i ctx).ratSub x.fst).pair x.snd)
  exact (v.pair (a.pair q0)).cons u

omit dv fv in
theorem Calc.settleVisit (k : Calc N s z) (j : Ready N s delay) (m : Ready N s mode)
    (a : Ready N s b) (c : Ready N s H) (u : Ready N s reads) :
    Calc N s (fun i => Listing.finish (z i) (delay i) (mode i) (b i) (H i) (reads i)) :=
  (((k.fst.fst.fst.use.ratAdd j).calc).pair k.fst.fst.snd).pair
    (m.pair (a.pair (c.pair (k.snd.fst.use.pair u)))).calc

omit dv fv in
theorem Calc.prependVisit (k : Calc N s z) (a : Calc N s out) :
    Calc N s (fun i => Listing.prepend (z i) (out i)) := by
  have script := k.fst.fst.snd.fst.append a.fst.snd.fst
  have paid := k.snd.fst.use.ratAdd a.snd.snd.snd.snd.fst.use
  have m := (a.snd.snd.snd.fst.pair (paid.calc.pair a.snd.snd.snd.snd.snd))
  exact (a.fst.fst.pair (script.pair a.fst.snd.snd)).pair
    (a.snd.fst.pair (a.snd.snd.fst.pair m))

omit dv fv in
theorem Calc.uniformExit (k : Calc N s z) (total : Ready N s R) (clock : Ready N s b)
    (size : Ready N s r) (charge : Ready N s W) (now : Ready N s time) :
    Calc N s (fun i => fixedOut (R i) (b i) (r i) (W i) (time i) (z i)) := by
  have a := clock.ratSub ((clock.ratDiv total).ratMul size)
  exact k.settleVisit (a.ratSub a) (a.const true) a k.snd.snd.use
    (clock.recordedAt now charge k.fst.snd.use)

omit dv fv in
theorem Calc.skipExit (k : Calc N s z) (total : Ready N s R) (clock : Ready N s b)
    (size : Ready N s r) :
    Calc N s (fun i => cutOut (R i) (b i) (r i) (z i)) := by
  have a := clock.defray (total.ratSub size)
  exact k.settleVisit ((clock.ratSub ((size.const 0).ratMul size)).ratSub a)
    (a.const false) a (a.const 0) (a.const [])

omit dv fv in
theorem Calc.continueExit (k : Calc N s z) (total : Ready N s R) (clock : Ready N s b)
    (size : Ready N s r) (charge : Ready N s W) (now : Ready N s time) (c : Code) :
    Calc N s (fun i => sellOut c (R i) (b i) (r i) (W i) (time i) (z i)) := by
  have a := clock.ratSub ((total.coverPart clock size c).ratMul size)
  have j := a.defray (total.ratSub size)
  have h0 := (clock.const 0).ratMax ((k.snd.snd.use.ratSub a).ratAdd j)
  exact k.settleVisit (a.ratSub j) (a.const (locked c.j)) j h0
    (clock.recordedAt now charge k.fst.snd.use)

omit dv fv in
theorem Calc.fullHold (k : Calc N s z) (clock : Ready N s b)
    (size : Ready N s r) (charge : Ready N s q) :
    Calc N s (fun i => spentAll (b i) (r i) (q i) (z i)) :=
  k.settleVisit (clock.const 0) (clock.const false) (clock.ratSub (charge.ratMul size))
    (clock.const 0) (clock.const [])

end OnlineRTSP.Bit

