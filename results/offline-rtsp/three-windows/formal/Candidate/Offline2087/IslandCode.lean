import Candidate.Offline2087.AxisCode
import Candidate.Offline2087.DispatchBill
namespace Offline2087.Island
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack

variable {I : Type} {n : I → Nat} {s : I → Expr} {C V : I → Type}
    [cc : ∀ i, Codec (C i)] [dc : ∀ i, DecidableEq (C i)] [fc : ∀ i, Faithful (C i)]
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {c : ∀ i, Axis (C i)} {x : ∀ i, C i} {z : ∀ i, V i} {t : I → Rat}
    {g f : ∀ i, Paint (C i) (V i)} {p : ∀ i, C i → List (V i)}
    {o : ∀ i, C i → V i} {d : ∀ i, Space (V i)}
    {l : ∀ i, List (Orbit.VisitAt (V i))} {u : ∀ i, List (V i)}
    {tape : ∀ i, Graph (V i)} {vs : ∀ i, List (V i)} {flag : ∀ i, V i → Bool}
theorem side_code (pool : Pool n s vs) (edges : Calc n s tape) (x : Calc n s z) :
    Apply n s (fun i => side (tape i) (z i)) :=
  Channel.below_code pool (edges.append
    (edges.map (fun _ => Channel.rev) (fun e _ => Channel.reverse_code e))) x

omit dc fc dv fv in
theorem offered_code (ports : Apply n s p) (old : Apply n s g) :
    Apply n s (fun i => offered (p i) (g i)) := by
  intro J y k x ctx b
  exact ((ports.pull k ctx).atArg b).append (Program.vertices ((old.pull k ctx).atArg b))

theorem last_code (pool : Pool n s vs) (a : AxisData n s C c)
    (ports : Apply n s p) (old : Apply n s g)
    (edges : Calc n s tape) (v : Calc n s z) :
    Calc n s (fun i => last (c i) (p i) (g i) (tape i) (z i)) := by
  have visit := offered_code ports old
  have r := side_code pool edges v
  have l := a.labels.data.filter (fun i => touches (c i) (p i) (g i) (tape i) (z i)) (by
    intro y x ctx
    have actual := (visit.pull Visit.i ctx).atArg x
    have b := r.pull Visit.i ctx
    have hit := actual.any (fun j => side (tape j.i) (z j.i))
      (fun q m => ((b.pull Visit.i m).atArg q).use)
    exact ((a.live.pull Visit.i ctx).atArg x).use.and hit)
  apply l.cheapest (l.headD a.seed) (c:=fun i => (c i).prize)
  intro J y k v ctx t
  exact ((a.pull k ctx).rank t).ofNat.ratNeg.calc

omit dv fv in
theorem part_code (edges : Calc n s tape) (keep : Apply n s flag) :
    Calc n s (fun i => part (tape i) (flag i)) :=
  edges.filter (fun i e => flag i e.1) (fun e c => ((keep.pull Visit.i c).atArg e.fst).use)

theorem programs (pool : Pool n s vs) (a : AxisData n s C c)
    (ports : Apply n s p) (old : Apply n s g) (edges : Calc n s tape)
    (keep : Apply n s flag) :
    Apply n s (fun i => extend (c i) (p i) (g i) (tape i) (flag i)) := by
  apply AxisData.append old
  intro J y k v ctx t
  apply part_code (edges.pull k ctx) (flag:=fun j =>
    area (c (k j)) (p (k j)) (g (k j)) (tape (k j)) (flag (k j)) (v j))
  intro K z u x h b
  have entry := last_code ((pool.pull k ctx).pull u h) ((a.pull k ctx).pull u h)
    ((ports.pull k ctx).pull u h) ((old.pull k ctx).pull u h) ((edges.pull k ctx).pull u h) b
  have i := (((keep.pull k ctx).pull u h).atArg b).use
  exact (i.and (entry.eq (t.pull u h))).calc

end Offline2087.Island
