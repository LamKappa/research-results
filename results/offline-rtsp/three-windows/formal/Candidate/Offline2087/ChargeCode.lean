import Candidate.Offline2087.TickCode
import Candidate.PairTime
namespace Offline2087.Channel
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Stack OnlineRTSP.Bit Offer Price Payment

open Window
namespace Desk
variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {f : ∀ i, Offer.Flow (V i)} {w : ∀ i, Offer.Flow.WindowData (V i)}
    {x : ∀ i, V i} {e : ∀ i, Edge (V i)} {a : ∀ i, Tape (V i)}
    {t : ∀ i, ArcId (V i)} {p : I → Rat} {j : I → Nat}
    {o : ∀ i, V i → Bool} {R : ∀ i, Rotation (V i)} {z : I → Circle.Cell}
    {h : ∀ i, Window.Ticket (V i) → Bool}
    {l : ∀ i, List (Window.Ticket (V i))} {r : ∀ i, Window.Ticket (V i)}
    {u : ∀ i, List (V i)}

    {m : ∀ i, Walks (V i)}
theorem ticketAt (d : Desk n s V f w) (row : Calc n s a) (outer : Apply n s o)
    (u : Calc n s t) :
    Calc n s (fun i => ((f i).assign (panel (f i) (a i))).ticket
      (f i).vs (w i).d (f i).r (o i) (t i)) := by
  have b := d.bill row u
  exact (orientation u).snd.pair (b.first.calc.pair
    (b.prize.calc.pair (direct outer u b.first).calc))

theorem invoice (d : Desk n s V f w) (row : Calc n s a) (outer : Apply n s o) :
    Calc n s (fun i => (f i).invoice (w i) ((f i).assign (panel (f i) (a i))) (o i)) := by
  apply row.map (fun i => ((f i).assign (panel (f i) (a i))).ticket
    (f i).vs (w i).d (f i).r (o i))
  intro y u ctx
  exact (d.pull Visit.i ctx).ticketAt (row.pull Visit.i ctx) (outer.pull Visit.i ctx) u

omit dv fv in
theorem unpack (r : Calc n s m) : Calc n s (fun i => tagWalk (m i)) := r

theorem served (p : Calc n s m) : Apply n s (fun i => (m i).hit) := by
  have t := unpack p
  exact next 2 (next 1 (next 0 initial t.fst) t.snd.fst) t.snd.snd

theorem remaining (d : Desk n s V f w) (row : Calc n s a)
    (outer : Apply n s o) (paths : Calc n s m) :
    Calc n s (fun i => (f i).output (w i).d ((f i).assign (panel (f i) (a i))) (o i) (m i)) := by
  let keep := fun i => ((f i).assign (panel (f i) (a i))).retain (f i).vs (w i).d (f i).r (o i) (m i)
  have p : Apply n s keep := by
    intro J y k x ctx v
    have t := (d.pull k ctx).ticketAt (row.pull k ctx) (outer.pull k ctx) v
    exact (((served paths).pull k ctx).atArg t).use.not.calc
  exact (row.masked p).map (fun _ => orient) (fun v _ => orientation v)

theorem settlement (d : Desk n s V f w) (nd : ∀ i, (f i).vs.Nodup) (row : Calc n s a)
    (outer : Apply n s o) :
    Calc n s (fun i =>
      let b := (f i).assign (panel (f i) (a i))
      let x := (f i).perform (w i) ((f i).invoice (w i) b (o i))
      (x,(f i).output (w i).d b (o i) x,(f i).finalPairs (w i).d b (o i) x)) := by
  have x := d.run nd (d.invoice row outer)
  have g := d.remaining row outer x
  exact x.pair (g.pair (d.vertices.repair d.vertices.data d.root d.metric g))

end Desk
end Offline2087.Channel
