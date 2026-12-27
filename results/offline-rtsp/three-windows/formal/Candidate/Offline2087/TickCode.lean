import Candidate.Offline2087.OfferDesk
import Candidate.Offline2087.QuotaProgram
namespace Offline2087.Channel
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Stack OnlineRTSP.Bit Offer Price Payment

open Window

def tagTicket {V : Type} (x : Ticket V) := (x.site,x.openAt,x.value,x.direct)
scoped instance ticketCodec {V : Type} [Codec V] : Codec (Ticket V) :=
  ⟨fun x => encode (tagTicket x)⟩
def tagWalk {V : Type} (x : Walks V) := (x.first,x.second,x.third)
scoped instance walkCodec {V : Type} [Codec V] : Codec (Walks V) :=
  ⟨fun x => encode (tagWalk x)⟩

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

omit dv fv in
theorem fields_ticket (b : Calc n s r) : Calc n s (fun i => tagTicket (r i)) := b
omit dv fv in
theorem initial : Apply n s (fun i => @Ticket.direct (V i)) := by
  intro J y k v ctx a
  exact (fields_ticket a).snd.snd.snd

theorem next (j : Nat) (old : Apply n s h) (done : Calc n s u) :
    Apply n s (fun i => after j (h i) (u i)) := by
  intro J y k v ctx a
  have x := fields_ticket a
  have v := x.snd.fst.use.le (ctx.const j)
  have t := x.fst.member (done.pull k ctx)
  exact ((old k _ ctx a).use.or (v.and t)).calc

theorem maxNat {x y : I → Nat}
    (l : Ready n s x) (r : Ready n s y) : Ready n s (fun i => max (x i) (y i)) :=
  ((l.le r).ite r l).same (fun i => by simp [Nat.max_def])

omit dv fv in
theorem contribution (d : Desk n s V f w) (j : Nat) (past : Apply n s h) (b : Calc n s r) :
    Ready n s (fun i => credit (fun x => values ((f i).Y x)) j (h i) (r i)) := by
  have data := fields_ticket b
  have v := data.snd.fst.use
  have a := (past.atArg b).use.not.and (v.le (v.const j))
  have k := maxNat v (v.const (j+1))
  have u := residual_code (X:=fun i => values ((f i).Y (r i).site)) k
    (fun z => ((d.score z).atArg data.fst).use)
  exact a.ite (data.snd.snd.fst.use.ratMul u) (v.const 0)

theorem scoreAt (d : Desk n s V f w) (j : Nat) (past : Apply n s h)
    (q : Calc n s l) (base : Calc n s x) :
    Apply n s (fun i => exclude (x i) (adjust (fun v => values ((f i).Y v)) j (h i) (l i))) := by
  intro J y k v ctx input
  have earned : Ready (fun u => n (k u)) y
      (fun u => adjust (fun m => values ((f (k u)).Y m)) j (h (k u)) (l (k u)) (v u)) := by
    apply (q.pull k ctx).sumOn
      (f:=fun u z => if z.site=v u then credit (fun m => values ((f (k u)).Y m)) j (h (k u)) z else 0)
    intro K y' a x' c b
    have ok := (fields_ticket b).fst.eq (input.pull a c)
    have u := ((d.pull k ctx).pull a c).contribution j ((past.pull k ctx).pull a c) b
    exact (ok.ite u (ok.const 0)).calc.same (fun _ => by simp only [decide_eq_true_eq];rfl)
  exact ((input.eq (base.pull k ctx)).ite (ctx.const (0:Rat)) earned).calc.same
    (fun i => by simp only [exclude,decide_eq_true_eq])

omit dv fv in
theorem rateAt (d : Desk n s V f w) (j : Nat) (bound : j<3) :
    Apply n s (fun i v => hitRate (values ((f i).Y v)) j) := by
  intro J y k v ctx input
  have point (r : Nat) := (((d.score r).pull k ctx).atArg input).use
  exact (((ctx.const Tail.q).ratMul (point j)).ratAdd
    ((ctx.const (Offer.Flow.third j)).ratMul (point 0))).calc.same
      (fun i => (Offer.Flow.rate_eq bound _).symm)

theorem walk (d : Desk n s V f w) (j : Nat) (bound : j<3) (nd : ∀ i, (f i).vs.Nodup)
    (past : Apply n s h) (q : Calc n s l) :
    Calc n s (fun i => (f i).path (w i) (l i) j (h i)) := by
  have base := d.anchors j bound
  have g : Program.Given n s V (fun i => (f i).visit (w i) (l i) j (h i)) :=
    ⟨d.vertices,nd,base,d.metric,d.funds j bound,d.scoreAt j past q base,d.rateAt j bound,d.radius⟩
  exact base.cons g.solver

theorem run (d : Desk n s V f w) (nd : ∀ i, (f i).vs.Nodup) (q : Calc n s l) :
    Calc n s (fun i => (f i).perform (w i) (l i)) := by
  have a := d.walk 0 (by decide) nd initial q
  have y := next 0 initial a
  have b := d.walk 1 (by decide) nd y q
  have c := d.walk 2 (by decide) nd (next 1 y b) q
  exact a.pair (b.pair c)

end Desk
end Offline2087.Channel
