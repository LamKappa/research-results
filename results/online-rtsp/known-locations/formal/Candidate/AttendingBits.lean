import Candidate.WalkLedger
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
variable {a0 : ∀ i, Listing.Station (V i)} {stops : ∀ i, List (Listing.Station (V i))}
    {x0 y0 : ∀ i, V i} {active : I → Bool} {ep : ∀ i, Refill.Episode (V i)}
    {token : ∀ i, Listing.Trip (V i)} {parts : ∀ i, V i → List (V i)}

omit dv fv in
theorem Calc.centerBit (site : Calc N s o) (need : Ready N s active) (dates : Apply N s π)
    (pass : Calc N s ep) :
    Calc N s (fun i => addCenter (o i) (π i) (active i) (ep i)) := by
  have stamp := pass.fst.use
  have notice : Apply N s (fun i => Geo.laterThan (π i) ((ep i).1)) :=
    fun ⦃_ _⦄ p y ctx w => ((stamp.pull p ctx).ratLt (dates p y ctx w).use).calc
  have blank : Calc N s (fun i => ([] : Drive.Script (V i))) := PT.const site.input .tip
  have mark := Calc.ifThen need (site.centerJob stamp notice) blank
  have empty : Calc N s (fun i => ([] : List (V i))) := PT.const site.input .tip
  have on0 := Calc.ifThen need site.singleton empty
  have rem : Calc N s (fun i => unpaidCenter (o i) (π i) (active i) (ep i).1) := by
    apply (Calc.ifThen ((dates.atArg site).use.ratLe stamp) empty on0).same
    intro i;simp only [decide_eq_true_eq,unpaidCenter,centerList]
  exact pass.fst.pair ((pass.snd.fst.append mark).pair (rem.append pass.snd.snd))

theorem Pool.beforeCenter (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i)))
    (dates : Apply N s π) (a : Calc N s a0) (now : Ready N s time)
    (total : Ready N s R) (clock : Ready N s b) (saved : Ready N s H)
    (terminal : Ready N s mode) (f : Book) :
    Calc N s (fun i => bare f (d i) (pool i) (π i) (a0 i) (mode i)
      (time i) (R i) (b i) (H i)) := by
  have size := a.snd.snd.fst.use
  have m := base.allot metric dates a.fst a.snd.fst now total clock saved size terminal f
  have zero := now.const (0:Rat)
  have credit := terminal.pair (clock.pair (saved.pair (zero.pair (now.const ([] : Listing.Journal)))))
  have blank : Calc N s (fun i => ([] : Drive.Script (V i))) := PT.const a.input .tip
  have keep := (now.calc.pair (blank.pair a.snd.fst)).pair credit.calc
  apply (Calc.ifThen (zero.ratLt size) m keep).same
  intro i;simp only [decide_eq_true_eq,bare,spares]

theorem Pool.atStation (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i)))
    (dates : Apply N s π) (a : Calc N s a0) (now : Ready N s time)
    (total : Ready N s R) (clock : Ready N s b) (saved : Ready N s H)
    (terminal : Ready N s mode) (f : Book) :
    Calc N s (fun i => handle f (d i) (pool i) (π i) (a0 i) (mode i)
      (time i) (R i) (b i) (H i)) :=
  let t := base.beforeCenter metric dates a now total clock saved terminal f
  (a.fst.centerBit a.snd.snd.snd.use dates (base.payWhole metric dates a.fst t.fst)).pair t.snd

omit dv fv in
theorem Calc.sumBasis (data : Calc N s stops) :
    Ready N s (fun i => sizeOfList (stops i)) :=
  data.sumOn (f:=fun _ a => a.2.2.1) (fun ⦃_ _⦄ _ _ _ v => v.snd.snd.fst)

end OnlineRTSP.Bit

