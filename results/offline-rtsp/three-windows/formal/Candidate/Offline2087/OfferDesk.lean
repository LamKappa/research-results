import Candidate.Offline2087.OfferPrice
namespace Offline2087.Channel
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Stack OnlineRTSP.Bit Offer Price Payment

namespace Desk
variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {f : ∀ i, Offer.Flow (V i)} {w : ∀ i, Offer.Flow.WindowData (V i)}
    {x : ∀ i, V i} {e : ∀ i, Edge (V i)} {a : ∀ i, Tape (V i)}
    {t : ∀ i, ArcId (V i)} {p : I → Rat} {j : I → Nat}
    {o : ∀ i, V i → Bool} {R : ∀ i, Rotation (V i)} {z : I → Circle.Cell}


omit dv fv in
theorem breaks (h : Desk n s V f w) (j : Nat) :
    Ready n s (fun i => (f i).cutsAt j) :=
  (h.vertices.data.vector (h.score j)).use

theorem small (h : Desk n s V f w) (j : Nat) (v : Ready n s p) :
    Apply n s (fun i x => (f i).port x || decide (values ((f i).Y x) j ≤ clamp (p i))) := by
  intro J y k x ctx z
  have u := ((h.score j).pull k ctx).atArg z
  have b := z.member (h.ports.pull k ctx)
  exact (b.or (u.use.ratLe (clamp_code (v.pull k ctx)))).calc

omit dv fv in
theorem near (h : Desk n s V f w) (low : Apply n s o) (v : Calc n s x) :
    Ready n s (fun i => distTo (w i).d
      (nearest (f i).vs (w i).d (f i).r (o i)) (x i)) := by
  have metric : Apply n s (fun i => (w i).d.d (x i)) := by
    intro J y k z ctx p
    have val := (h.metric.pull k ctx).atArg ((v.pull k ctx).pair p)
    exact val
  have chosen := (h.vertices.data.masked low).cheapest h.root metric
  exact (metric.atArg (Calc.ifThen (low.atArg v).use v chosen)).use

def entry {V : Type} [DecidableEq V] (f : Offer.Flow V) (w : Offer.Flow.WindowData V)
    (a : Tape V) (e : ArcId V) :=
  (f.assign (panel f a)).sourceArc f.vs w.d f.r e

theorem diff (h : Desk n s V f w) (u : Calc n s t) (j : Nat) :
    Apply n s (fun i => (entry (f i) (w i) (a i) (t i)).diff j) := by
  intro J y k z ctx p
  have here := h.pull k ctx
  have small := here.small j p.use
  have e := orientation (u.pull k ctx)
  exact ((here.near small e.fst).ratSub (here.near small e.snd)).calc

theorem bill (h : Desk n s V f w) (l : Calc n s a) (v : Calc n s t) :
    Bill n s (fun i => entry (f i) (w i) (a i) (t i)) := by
  have r := orientation v
  have c := (h.metric.atArg r).use
  have dep := h.minimum l r.snd
  refine ⟨c,band v,h.starts l v,fun j => ((h.score j).atArg r.snd).use,
    fun j => ((h.score j).atArg r.fst).use,dep,
    fun j => Circle.integral (h.breaks j) (h.diff (a:=a) v j),?_⟩
  intro j
  let u := fun i => entry (f i) (w i) (a i) (t i)
  apply Circle.integral (h.breaks j)
    (f:=fun i s => toss ((u i).minor j) s * ((u i).cost+(u i).diff j s))
  intro J y k z ctx p
  have b := ((h.diff (a:=a) v j).pull k ctx).atArg p
  exact ((toss_code ((dep j).pull k ctx) p.use).ratMul ((c.pull k ctx).ratAdd b.use)).calc

omit dv fv in
theorem direct {b : I → Nat} (hit : Apply n s o) (v : Calc n s t)
    (k : Ready n s b) :
    Ready n s (fun i => o i (orient (t i)).2 && decide (b i<3)) :=
  (hit.atArg (orientation v).snd).use.and (k.lt (k.const 3))

theorem scoreRow (h : Desk n s V f w) (l : Calc n s a) (outer : Apply n s o) :
    Ready n s (fun i => (f i).bill (w i).d ((f i).assign (panel (f i) (a i))) (o i)) := by
  apply l.sumOn (f:=fun i => ((f i).assign (panel (f i) (a i))).offer (f i).vs (w i).d (f i).r (o i))
  intro J y k v ctx p
  have r := (h.pull k ctx).bill (l.pull k ctx) p
  exact (r.quote (direct (outer.pull k ctx) p r.first)).calc

end Desk
end Offline2087.Channel
