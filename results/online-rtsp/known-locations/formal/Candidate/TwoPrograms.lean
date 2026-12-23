import Candidate.RackTime
namespace OnlineRTSP.Bit
open Stack Route Network
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool X Y : ∀ i, List (V i)} {d : ∀ i, Space (V i)}
    {P : ∀ i, Rules (V i)} {N M : I → Nat} {a b : ∀ i, V i}
    {legs paths : ∀ i, Series (V i)} {p : ∀ i, Leg (V i)} {ticket : ∀ i, Route.Record (V i)}
    {z y : ∀ i, Plan (V i)} {rows : ∀ i, List (Plan (V i))} {bundle : ∀ i, Bundle (V i)}

variable {profit : ∀ i, V i → Rat} {required : ∀ i, V i → Bool}
    {rack : ∀ i, V i → Tariff}


theorem Pool.shortLeg (h : Pool n s pool) (x : Calc n s X) (v : Calc n s p) :
    Calc n s (fun i => Route.shortLeg (X i) (p i)) := by
  have endAt := h.endpoint v.snd.fst v.snd.snd
  have free := (x.erase v.snd.fst).erase endAt
  have order := (free.record v.snd.snd).append endAt.singleton
  exact v.fst.pair (v.snd.fst.pair order)

theorem Pool.shorten (h : Pool n s pool) (x : Calc n s X) (v : Calc n s z) :
    Calc n s (fun i => Route.shorten (X i) (z i)) :=
  (v.fst.map (fun i => Route.shortLeg (X i)) (fun u ctx =>
    (h.pull Visit.i ctx).shortLeg (x.pull Visit.i ctx) u)).pair v.snd

theorem Pool.pairBook (h : Pool n s pool) (x : Calc n s X) (o : Calc n s a) (v : Calc n s b)
    (spec : Accuracy)
    (work : MenuTime n s pool P (fun i => places (X i).length) (fun i => maxUnit (X i).length)) :
    Calc n s (fun i => Route.pairBook (P i) (X i) (a i) (b i) spec) := by
  have orders := work.book x spec 2
  have start := (x.code.const true).calc.pair (o.pair v)
  have last := (x.code.const false).calc.pair (v.pair o)
  have key : Calc n s (fun i => Route.endpoints (a i) (b i)) := start.cons last.singleton
  have keep := orders.filter (fun i t => decide (Route.signature t.1=endpoints (a i) (b i)))
    (fun w ctx => ((h.pull Visit.i ctx).signature w.fst).eq (key.pull Visit.i ctx))
  exact keep.map (fun i => Route.shorten (X i)) (fun r ctx =>
    (h.pull Visit.i ctx).shorten (x.pull Visit.i ctx) r)

omit dv fv in
theorem Pool.bounty (h : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (x : Calc n s X) (req : Apply n s required) (earn : Apply n s profit) :
    MenuTime n s pool (fun i => Route.bounty (d i) (X i) (required i) (profit i))
      (fun i => places (X i).length) (fun i => maxUnit (X i).length) := by
  have sz := x.asDisplay.num
  refine ⟨h,metric,sz.coin,req,?_,sz.places,sz.maxUnit⟩
  intro J z p a ctx v
  have val := (earn p a ctx v).use
  have ticket : Ready (fun j => n (p j)) z (fun j => prize (profit (p j) (a j))) :=
    (ctx.const true).pair ((ctx.const 0).pair ((ctx.const 0).pair (val.pair (ctx.const (0,0)))))
  exact ((ctx.const zeroTicket).cons (ticket.cons (ctx.nil _))).calc

def Rates (n : I → Nat) (s : I → Expr) (rack : ∀ i, V i → Tariff) :=
  ∀ ⦃J : Type⦄ ⦃z : J → Expr⦄ (p : J → I) (x : ∀ j, V (p j)),
    Ready (fun j => n (p j)) z (fun j => s (p j)) →
    Calc (fun j => n (p j)) z x → Rack (fun j => n (p j)) z (fun j => rack (p j) (x j))

omit dv fv in
theorem Pool.priced (h : Pool n s pool) (metric : Apply n s (fun i => fare (d i)))
    (x : Calc n s X) (req : Apply n s required) (cost : Rates n s rack) :
    MenuTime n s pool (fun i => prices (d i) (X i) (required i) (rack i))
      (fun i => places (X i).length) (fun i => maxUnit (X i).length) := by
  have sz := x.asDisplay.num
  refine ⟨h,metric,sz.coin,req,?_,sz.places,sz.maxUnit⟩
  intro J z p a ctx v
  exact ((cost p a ctx v).options ((sz.reindex p).after ctx)).calc

end OnlineRTSP.Bit
