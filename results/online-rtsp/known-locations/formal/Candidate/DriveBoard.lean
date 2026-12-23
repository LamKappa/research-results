import Candidate.GivenSteps
import Candidate.FrontTape
namespace OnlineRTSP.Bit
open Stack Network Advance Deterministic
variable {I J : Type} {N : I→Nat} {s : I→Expr} {V : I→Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {m : ∀ i, Dock (V i)} {r : ∀ i, V i→Rat} {L : Nat}
    {v w : ∀ i, V i} {B C time : I→Rat} {actor : I→Action} {g : Enclose.Book}

variable {pool line : ∀ i, List (V i)} {d : ∀ i, Space (V i)} {o x home : ∀ i, V i}
    {tasks : ∀ i,V i→Advance.Task (V i)}

omit dv fv in
theorem Calc.workOf (l : Calc N s line) (t : Apply N s tasks) :
    Ready N s (fun i => Advance.workOf (tasks i) (line i)) :=
  l.sumOn (f:=fun i a => (tasks i a).2) (fun ⦃_ _⦄ p x ctx u => (t p x ctx u).snd)

omit dv fv in
theorem Pool.arrivals (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i)))
    (t : Apply N s tasks) (root : Calc N s o) (clock : Ready N s time)
    (l : Calc N s line) (v0 : Calc N s v) :
    Ready N s (fun i => Advance.arrives (d i) (tasks i) (o i) (time i) (line i) (v i)) :=
  (clock.ratAdd (base.via root v0 l metric)).ratAdd (l.workOf t)

omit dv fv in
theorem Pool.endBefore (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i)))
    (t : Apply N s tasks) (root : Calc N s o) (clock : Ready N s time)
    (l : Calc N s line) :
    Ready N s (fun i => Advance.endBefore (d i) (tasks i) (o i) (time i) (line i)) :=
  (clock.ratAdd (base.road root l metric)).ratAdd (l.workOf t)

omit dv fv in
theorem Pool.emitColumn (base : Pool N s pool) (metric : Apply N s (fun i => fare (d i)))
    (t : Apply N s tasks) (x0 : Calc N s x) (last : Calc N s home) (clock : Ready N s time)
    (l : Calc N s line) :
    Calc N s (fun i => (Advance.column (d i) (tasks i) (home i) (x i) (time i) (line i)).2) := by
  have list : Calc N s (fun i => earlierStops (line i)) := by
    simp only [recorded_stops]
    exact (base.prefixes l).map _ (fun v _ => v.fst.pair v.snd.reverse.rest.reverse)
  have run := list.flatMap (fun i => Advance.segment (d i) (tasks i) (x i) (time i)) (by
    intro y u ctx
    have b := base.pull Visit.i ctx
    have d0 := metric.pull Visit.i ctx
    have h := t.pull Visit.i ctx
    have v := x0.pull Visit.i ctx
    have z := clock.pull Visit.i ctx
    have s := b.endBefore d0 h v z u.snd
    have r := b.arrivals d0 h v z u.snd u.fst
    have act := b.carry d0 u.fst u.fst r (h.atArg u.fst).fst
    exact (s.calc.pair (u.fst.pair (ctx.const false).calc)).cons act)
  have done := base.endBefore metric t x0 clock l
  exact (run.append (done.calc.pair (last.pair (clock.const false).calc)).singleton).same
    (fun _ => (emit_route ..).symm)

end OnlineRTSP.Bit

