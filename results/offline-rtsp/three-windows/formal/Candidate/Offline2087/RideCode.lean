import Candidate.Offline2087.AxisCode
import Candidate.Offline2087.PreClock
import Candidate.Offline2087.ChargeCode
namespace Offline2087.Pre
open scoped Offline2087.Channel
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack
variable {I : Type} {n : I → Nat} {s : I → Expr} {C V : I → Type}
    [cc : ∀ i, Codec (C i)] [dc : ∀ i, DecidableEq (C i)] [fc : ∀ i, Faithful (C i)]
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {c : ∀ i, Axis (C i)} {x : ∀ i, C i} {z : ∀ i, V i} {t : I → Rat}
    {g f : ∀ i, Paint (C i) (V i)} {p : ∀ i, C i → List (V i)}
    {o : ∀ i, C i → V i} {d : ∀ i, Space (V i)}
    {l : ∀ i, List (Orbit.VisitAt (V i))} {u : ∀ i, List (V i)}
    {w : ∀ i, Offer.Walks (V i)}
omit dv fv in
theorem program (m : AxisData n s C c) (v : Apply n s o)
    (xs : Calc n s l) (r : Calc n s w) :
    Apply n s (fun i => ride (c i) (o i) (l i) (w i)) := by
  have a := xs.filter (fun _ p => Circle.early p.2) (fun u _ => Channel.early_code u.snd.use)
  have b := xs.filter (fun _ p => Circle.rear p.2) (fun u _ => Channel.rear_code u.snd.use)
  have walk (j) (x : Calc n s (fun i => Offer.Flow.tourList (w i) j)) :
      Apply n s (fun i => window (c i) (o i) (w i) j) := by
    have root := m.place (m.seed.code.const (Offer.Flow.time j))
    exact AxisData.loopAt root (v.atArg root) x
  have z := Channel.Desk.unpack r
  exact AxisData.append (AxisData.append (m.rides a v) (m.rides b v))
    (AxisData.append (AxisData.append (walk 0 z.fst) (walk 1 z.snd.fst)) (walk 2 z.snd.snd))
end Offline2087.Pre
