import Candidate.Offline2087.TwoTrees
import Candidate.StaticBits

namespace Offline2087.Program
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack
open Quota

theorem moves_names {A : Type} (x : A) (l : List A) :
    (Flow.names l).map (fun j => ((x::l).get (Fin.castSucc j),l.get j)) = moves x l := by
  unfold Flow.names
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    simp only [List.length_cons,List.finRange_succ,List.map_cons,List.map_map,moves]
    exact congrArg (List.cons (x,a)) (ih a)

variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] {l vs : ∀ i, List (V i)} {a : ∀ i, V i}
    {g b : ∀ i, Graph (V i)} {k : I → Nat}

theorem take (h : Calc n s l) (u : Ready n s k) :
    Calc n s (fun i => (l i).take (k i)) := by
  apply Display.calc
  exact (h.asDisplay.values.take u).same (a':=fun i => ((l i).take (k i)).map encode)
    (fun i => by rw [List.map_take])

theorem drop (h : Calc n s l) (u : Ready n s k) :
    Calc n s (fun i => (l i).drop (k i)) := by
  apply Display.calc
  exact (h.asDisplay.values.drop u).same (a':=fun i => ((l i).drop (k i)).map encode)
    (fun i => by rw [List.map_drop])

theorem range1 (h : Calc n s l) :
    Calc n s (fun i => List.range ((l i).length+1)) :=
  (h.asDisplay.num.plus (v:=fun _ => 1) (h.code.const [()])).range.calc

theorem allWords (h : Calc n s l) (r : Nat) :
    Calc n s (fun i => choices (l i) r) := by
  have empty : Calc n s (fun i => ([] : List (V i))) := PT.const h.input .tip
  induction r with
  | zero => exact empty.singleton
  | succ r ih =>
    apply empty.cons
    apply h.flatMap (fun i v => (choices (l i) r).map (v :: ·))
    intro z v ctx
    apply (ih.pull Visit.i ctx).map
    intro z' other q
    exact (v.pull Visit.i q).cons other

theorem intervals (h : Calc n s l) : Calc n s (fun i => Quota.intervals (l i)) := by
  unfold Quota.intervals
  have e := range1 h
  apply e.flatMap
  intro z start ctx
  have suffix := drop (h.pull Visit.i ctx) start.use
  apply (e.pull Visit.i ctx).map
  intro z' len u
  exact take (suffix.pull Visit.i u) len.use

theorem vertices (h : Calc n s g) :
    Calc n s (fun i => Quota.vertices (g i)) :=
  (h.map (fun _ => Prod.fst) (fun e _ => e.fst)).append
    (h.map (fun _ => Prod.snd) (fun e _ => e.snd))

theorem fragments (pool : Calc n s vs) (h : Calc n s g) :
    Calc n s (fun i => Quota.fragments (vs i) (g i)) := by
  have links := allWords pool.graph 4
  unfold Quota.fragments
  apply h.cons
  apply (intervals (h.append h)).flatMap
  intro z prefixGraph ctx
  apply (pool.pull Visit.i ctx).flatMap
  intro z' point sub
  have fix := (prefixGraph.pull Visit.i sub).append (point.pair point).singleton
  apply ((links.pull Visit.i ctx).pull Visit.i sub).map
  intro z'' pay t
  exact (fix.pull Visit.i t).append pay

theorem moves (x : Calc n s a) (z : Calc n s l) :
    Calc n s (fun i => Network.moves (a i) (l i)) := by
  have h : Calc n s (fun i => (Flow.names (l i)).map
      (fun j => (((a i)::(l i)).get (Fin.castSucc j),(l i).get j))) := by
    apply z.names.data.map
    intro v j q
    have prev : Calc (fun k => n k.i) v (fun k => Fin.castSucc k.a) := j
    exact (((x.cons z).pull Visit.i q).finGet prev).pair ((z.pull Visit.i q).finGet j)
  exact h.same (fun _ => moves_names ..)

theorem via {d : ∀ i, Space (V i)} (metric : Apply n s (fun i => Network.fare (d i)))
    (x : Calc n s a) (z : Calc n s l) :
    Ready n s (fun i => Network.via (d i) (a i) (a i) (l i)) :=
  (moves x (z.append x.singleton)).sumOn metric

variable [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {d : ∀ i, Space (V i)} {p : ∀ i, V i → Rat} {Q : I → Rat}

theorem gain (pool : Calc n s vs) (scores : Apply n s p) (z : Calc n s l) :
    Ready n s (fun i => Quota.gain (vs i) (p i) (l i)) := by
  apply pool.sumOn (f:=fun i x => if x ∈ l i then p i x else 0)
  intro J y t v ctx val
  have prize := scores t v ctx val
  have k := val.member (z.pull t ctx)
  exact (Calc.ifThen k prize (k.const (0:Rat)).calc).same
    (fun _ => by simp only [decide_eq_true_eq])

theorem best {xs : ∀ i, List (List (V i))}
    (pool : Calc n s vs) (metric : Apply n s (fun i => Network.fare (d i)))
    (scores : Apply n s p) (x : Calc n s a) (q : Ready n s Q) (z : Calc n s xs) :
    Calc n s (fun i => Quota.best (vs i) (d i) (p i) (a i) (Q i) (xs i)) := by
  unfold Quota.best
  refine Calc.cheapest ?_ pool ?_
  · apply z.filter (fun i l => decide (Q i ≤ Quota.gain (vs i) (p i) (a i :: l)))
    intro y l ctx
    have b := gain (pool.pull Visit.i ctx) (scores.pull Visit.i ctx)
      ((x.pull Visit.i ctx).cons l)
    exact (q.pull Visit.i ctx).ratLe b
  · intro J y t v ctx val
    exact (via (metric.pull t ctx) (x.pull t ctx) val).calc

theorem interpolate (pool : Pool n s vs) (metric : Apply n s (fun i => Network.fare (d i)))
    (scores : Apply n s p) (x : Calc n s a) (q : Ready n s Q)
    (base : Calc n s g) (extra : Calc n s b) :
    Calc n s (fun i => Quota.interpolate (vs i) (d i) (p i) (a i) (Q i) (g i) (b i)) := by
  apply best pool.data metric scores x q
  apply (fragments pool.data extra).map (fun i u => pathOf (a i) (g i++u))
  intro z u c
  exact (pool.pull Visit.i c).euler (x.pull Visit.i c) ((base.pull Visit.i c).append u)

end Offline2087.Program
