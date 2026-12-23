import Candidate.WalkState
import Candidate.TraceProgram
namespace OnlineRTSP.Bit
open Stack Network Drive
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool vs roots late hi l u : ∀ i, List (V i)}
    {o x y : ∀ i, V i} {e : ∀ i, Edge (V i)} {w : ∀ i, Edge (V i) → Rat}
    {g h : ∀ i, Graph (V i)} {trail : ∀ i, Branch.Trail (V i)} {idx : I → Nat}

variable {d : ∀ i, Space (V i)} {r : ∀ i, V i → Rat} {f : ∀ i, Drive.Stops (V i)}
    {q : ∀ i, Drive.ScanState (V i)} {budget : I → Nat} {time : I → Rat}


def station {W : Type} (f : Drive.Stops W) (r : W → Rat) (p : W × Rat) := f r p.1 p.2

def stateSize (P k m : Nat) :=
  let r := 8*m+7
  P+(r+seqLimit (P+(r+r+1)+1) k+1)+1

theorem journal_bound {W : Type} [Codec W] {pool : List W} {k m : Nat} {q : ScanState W}
    (full : ∀ v, v ∈ pool) (lim : q.2.2.length ≤ k) (small : SmallState q m) :
    width q ≤ stateSize (width pool) k m := by
  have a := width_mem (full q.1)
  have b : width q.2.1 ≤ 8*m+7 := by have := (rwidth q.2.1).2;have := small.1;omega
  have step (p : Moment W) (hit : p ∈ q.2.2) :
      width p ≤ width pool+(8*m+7+(8*m+7)+1)+1 := by
    rw [show p=(p.1,p.2.1,p.2.2) from rfl,width_pair,width_pair]
    have := width_mem (full p.1);have := small.2 p hit
    have := (rwidth p.2.1).2;have := (rwidth p.2.2).2;omega
  rw [show q=(q.1,q.2.1,q.2.2) from rfl,width_pair,width_pair]
  exact Nat.add_le_add (Nat.add_le_add a
    (Nat.add_le_add (Nat.add_le_add b (Nat.le_trans (width_list step)
      (Nat.add_le_add (Nat.mul_le_mul_left _ lim) (Nat.le_refl _)))) (Nat.le_refl _))) (Nat.le_refl _)

theorem state_bound {P k m : I → Nat} (a : Bounded n P) (b : Bounded n k) (c : Bounded n m) :
    Bounded n (fun i => stateSize (P i) (k i) (m i)) := by
  have one := Bounded.const n 1
  have h := ((Bounded.const n 8).times c).plus (Bounded.const n 7)
  have t := seq_budget ((a.plus ((h.plus h).plus one)).plus one) b
  exact (a.plus ((h.plus t).plus one)).plus one

omit dv fv in
theorem Calc.pass (v : Calc n s q) (metric : Apply n s (fun i => fare (d i)))
    (plans : Apply n s (fun i => station (f i) (r i))) (p : Calc n s y) :
    Calc n s (fun i => Drive.pass (d i) (f i) (r i) (q i) (y i)) := by
  have stamp := v.snd.fst.use.ratAdd (metric.atArg (v.fst.pair p)).use
  have act := plans.atArg (p.pair stamp.calc)
  have entry := p.pair (v.snd.fst.pair stamp.calc)
  exact p.pair ((stamp.ratAdd act.fst.use).calc.pair (v.snd.snd.append entry.singleton))

omit dv fv in
theorem Pool.accumulate (base : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (plans : Apply n s (fun i => station (f i) (r i))) (w : Bounded n budget)
    (safe : ∀ i, Growth (d i) (f i) (r i) (budget i)) (start : Calc n s x)
    (clock : Ready n s time) (line : Calc n s l) :
    Calc n s (fun i => advance (d i) (f i) (r i) (x i) (time i) (l i)) := by
  have blank : Calc n s (fun i => ([] : List (Moment (V i)))) := PT.const start.input .tip
  apply line.scan (fun i => advance (d i) (f i) (r i) (x i) (time i))
    (start.pair (clock.calc.pair blank))
  · have k := line.asDisplay.num.bound
    have bound := state_bound base.bound k (clock.ratBound.plus (k.times w))
    apply (bound.reindex Visit.i).le
    intro j
    obtain ⟨a,b⟩ := advance_small (safe j.i) (x j.i) (time j.i) j.prev
    have lim := Nat.add_le_add (Nat.le_refl (OnlineRTSP.width (time j.i)))
      (Nat.mul_le_mul_right (budget j.i) j.steps)
    exact journal_bound (base.full j.i) (Nat.le_trans (Nat.le_of_eq a) j.steps)
      ⟨Nat.le_trans b.1 lim,fun p m => ⟨Nat.le_trans (b.2 p m).1 lim,Nat.le_trans (b.2 p m).2 lim⟩⟩
  · intro z v old ctx
    exact (old.pass (metric.pull Visit.i ctx) (plans.pull Visit.i ctx) v).same
      (fun _ => by unfold advance;rw [List.foldl_append];rfl)

end OnlineRTSP.Bit
